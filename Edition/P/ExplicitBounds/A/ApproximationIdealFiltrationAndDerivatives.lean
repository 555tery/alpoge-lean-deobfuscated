/- Reading edition
Develops monotonicity and multiplicativity of approximation ideals, builds a
coefficientwise filtration on polynomial coefficients, and uses Witt degree bounds to show
derivatives lose at most their index weight.
-/

import P.ExplicitBounds.R.RothMethodComponentStatements
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

noncomputable section
namespace ArithBounds.RothTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section approximationIdeal
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (CoordPolynomial K dep)}

omit [Fact p.Prime] in
theorem indexWeight_single_one (v : CoordIndex dep) :
    indexWeight p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [indexWeight, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, coordWeight]

theorem one_mem_approximationIdeal_of_nonpos {t : ℝ} (ht : t ≤ 0) : (1 : CoordPolynomial K dep) ∈ approximationIdeal p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [mem_weightedDegGeOne]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [indexWeight] using ht

theorem mem_approximationIdeal_of_nonpos {t : ℝ} (ht : t ≤ 0) (Q : CoordPolynomial K dep) : Q ∈ approximationIdeal p K dep n f t := by
  simpa using (approximationIdeal p K dep n f t).mul_mem_left Q (one_mem_approximationIdeal_of_nonpos ht)

theorem approximationIdeal_antitone {s t : ℝ} (h : s ≤ t) : approximationIdeal p K dep n f t ≤ approximationIdeal p K dep n f s := by
  unfold approximationIdeal
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [mem_weightedDegGeOne] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

theorem approximationIdeal_mul_le (s t : ℝ) :
    approximationIdeal p K dep n f s * approximationIdeal p K dep n f t ≤ approximationIdeal p K dep n f (s + t) := by
  unfold approximationIdeal
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, mul_mem_weight_ge hA hB, by simp⟩

theorem coeff_mem_approximationIdeal {j : ℕ} (hj : j < n) :
    f.coeff j ∈ approximationIdeal p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : CoordIndex (fun _ : Unit => n)) : CoordPolynomial K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact ev_X _ _⟩)
  rw [mem_weightedDegGeOne]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (indexWeight_single_one (p := p) (dep := fun _ : Unit => n)
      (⟨((), j), hj⟩ : CoordIndex (fun _ : Unit => n))).ge

variable (p K dep n f) in
def coeffwiseIdealSubgroup (t : ℝ) : AddSubgroup (CoordPolynomial (CoordPolynomial K dep) dep) where
  carrier := {G | ∀ J : WittMultiIndex dep, G.coeff J ∈ approximationIdeal p K dep n f (t - indexWeight p 1 J)}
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

theorem mem_coeffwiseSubgroup_iff {t : ℝ} {G : CoordPolynomial (CoordPolynomial K dep) dep} :
    G ∈ coeffwiseIdealSubgroup p K dep n f t ↔ ∀ J : WittMultiIndex dep, G.coeff J ∈ approximationIdeal p K dep n f (t -
        indexWeight p 1 J) :=
        Iff.rfl

theorem mem_coeffwiseSubgroup_of_nonpos {t : ℝ} (ht : t ≤ 0)
    (G : CoordPolynomial (CoordPolynomial K dep) dep) : G ∈ coeffwiseIdealSubgroup p K dep n f t :=
  mem_coeffwiseSubgroup_iff.2 fun J => mem_approximationIdeal_of_nonpos
    (by linarith [indexWeight_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

theorem coeffwiseSubgroup_antitone {s t : ℝ} (h : s ≤ t) : coeffwiseIdealSubgroup p K dep n f t ≤ coeffwiseIdealSubgroup p K dep n f s :=
  fun _ hG => mem_coeffwiseSubgroup_iff.2 fun J => approximationIdeal_antitone (by linarith) (mem_coeffwiseSubgroup_iff.1 hG J)

theorem coeffwiseSubgroup_mul_mem {s t : ℝ} {G H : CoordPolynomial (CoordPolynomial K dep) dep} (hG :
    G ∈ coeffwiseIdealSubgroup p K dep n f s)
    (hH : H ∈ coeffwiseIdealSubgroup p K dep n f t) : G * H ∈ coeffwiseIdealSubgroup p K dep n f (s + t) := by
  classical
  rw [mem_coeffwiseSubgroup_iff]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hIndexJ : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - indexWeight p 1 J = (s - indexWeight p 1 x.1) + (t - indexWeight p 1 x.2) := by
    rw [← hIndexJ, multiIndexWeight_add]
    ring
  rw [hd]
  exact approximationIdeal_mul_le _ _ (Ideal.mul_mem_mul (mem_coeffwiseSubgroup_iff.1 hG x.1) (mem_coeffwiseSubgroup_iff.1 hH x.2))

theorem coeffwiseSubgroup_pow_mem {t : ℝ} {G : CoordPolynomial (CoordPolynomial K dep) dep} (hG :
    G ∈ coeffwiseIdealSubgroup p K dep n f t) (k : ℕ) :
    G ^ k ∈ coeffwiseIdealSubgroup p K dep n f (k * t) := by
  induction k with
  | zero => exact mem_coeffwiseSubgroup_of_nonpos (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := coeffwiseSubgroup_mul_mem ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

theorem coeffwiseSubgroup_prod_mem {σ : Type} (s : Finset σ) (g : σ → CoordPolynomial (CoordPolynomial K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ coeffwiseIdealSubgroup p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ coeffwiseIdealSubgroup p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mem_coeffwiseSubgroup_of_nonpos (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeffwiseSubgroup_mul_mem (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end approximationIdeal

section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p)}

variable (p n α β) in
def linearFormFiltration : WittAuxiliary.Filtration2 (CoordPolynomial (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n)) where
  F x := coeffwiseIdealSubgroup p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β)
      (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := mem_coeffwiseSubgroup_of_nonpos (by simp) _
  mul := by
    intro x y a b ha hb
    have h := coeffwiseSubgroup_mul_mem ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p /
        (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ coeffwiseIdealSubgroup p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β)
        (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

theorem coeffwiseFiltration_apply_neg_pow (j : ℕ) : (linearFormFiltration p n α β).F (-1 * (p : ℤ) ^ j) =
    coeffwiseIdealSubgroup p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β)
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change coeffwiseIdealSubgroup p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β)
      (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

theorem hasWittDegreeBound_zero (m : ℕ) (a : WittVector p (CoordPolynomial (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))) :
    WittAuxiliary.HasWittDegreeBound (linearFormFiltration p n α β) 0 m a :=
  fun _ _ => mem_coeffwiseSubgroup_of_nonpos (by simp) _

theorem hasWittDegreeBound_wittVariable (m : ℕ) (l : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (linearFormFiltration p n α β) (-1) m (wittVariables p (constDepth n)
        (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) l) := by
  intro j _
  rw [coeffwiseFiltration_apply_neg_pow]
  by_cases hj : j < n
  · have hc : (wittVariables p (constDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : CoordIndex (constDepth n)) : CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n)) := by
      simp [wittVariables, constDepth, hj]
    rw [hc, mem_coeffwiseSubgroup_iff]
    intro J
    erw [coeff_X']
    split_ifs with hIndexJ
    · subst hIndexJ
      exact one_mem_approximationIdeal_of_nonpos (sub_nonpos.2
        (indexWeight_single_one (p := p) (dep := constDepth n) (⟨(l, j), hj⟩ : CoordIndex (constDepth n))).ge)
    · exact zero_mem _
  · have hc : (wittVariables p (constDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) l).coeff j = 0 := by
      simp [wittVariables, constDepth, hj]
    rw [hc]
    exact zero_mem _

theorem hasWittDegreeBound_linearForm {m : ℕ} (hm : m < n) :
    WittAuxiliary.HasWittDegreeBound (linearFormFiltration p n α β) (-1) m
      (WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →+* CoordPolynomial
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))
        (linearWittForm p n α β)) := by
  intro j hj
  rw [coeffwiseFiltration_apply_neg_pow, WittVector.map_coeff, mem_coeffwiseSubgroup_iff]
  intro J
  rw [coeff_C]
  split_ifs with hIndexJ
  · subst hIndexJ
    rw [show indexWeight p 1 (0 : WittMultiIndex (constDepth n)) = 0 by simp [indexWeight], sub_zero]
    exact coeff_mem_approximationIdeal (hj.trans_lt hm)
  · exact zero_mem _

theorem additionPullback_coeff_mem {j : ℕ} (hj : j < n) :
    wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) ((linearWittForm p n α β).coeff j) ∈
      coeffwiseIdealSubgroup p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β)
          ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      WittVector.map (wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) :
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →+* CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))) γ) =
      WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →+* CoordPolynomial
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))) γ) =
      WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) :
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →+* CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))
        (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) l)) =
      WittVector.truncate n
        (WittVector.map
            (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →+* CoordPolynomial
                (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))
          (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) l) + wittVariables p (constDepth n)
              (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) l) :=
    fun l => truncate_map_ev_genericWitt (K := PrimeCoordinates.PrimeFieldClosure p) (dep := constDepth n)
      (CoordinateFamily.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
          (constDepth n) →+* CoordPolynomial (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))
          (constDepth n))
        (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)) + wittVariables p (constDepth n)
            (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))) l
  have key : WittVector.truncate n
      (WittVector.map (wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) :
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →+* CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n)) (linearWittForm p n α β)) =
      WittVector.truncate n
        (WittVector.map
            (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →+* CoordPolynomial
                (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))
          (linearWittForm p n α β) +
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))) α *
            wittVariables p (constDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) 0 +
          WittVector.map
              (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
                  (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))) β *
            wittVariables p (constDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) 1)) := by
    simp only [linearWittForm, map_add, map_mul, hα, hα', ht]
    ring
  have hc : wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) ((linearWittForm p n α β).coeff j) =
      (WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →+* CoordPolynomial
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))
          (linearWittForm p n α β) +
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))) α *
            wittVariables p (constDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) 0 +
          WittVector.map
              (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
                  (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))) β *
            wittVariables p (constDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : WittAuxiliary.HasWittDegreeBound (linearFormFiltration p n α β) (-1) j
      (WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →+* CoordPolynomial
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))
          (linearWittForm p n α β) +
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))) α *
            wittVariables p (constDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) 0 +
          WittVector.map
              (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
                  (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n))) β *
            wittVariables p (constDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) 1)) :=
    (hasWittDegreeBound_linearForm hj).add ((((hasWittDegreeBound_zero j _).mul (hasWittDegreeBound_wittVariable j 0)).add
      ((hasWittDegreeBound_zero j _).mul (hasWittDegreeBound_wittVariable j 1))).of_eq2 (by norm_num))
  have h := hI j le_rfl
  rw [coeffwiseFiltration_apply_neg_pow] at h
  rw [hc]
  exact h

theorem additionPullback_eval_mem {ν : ℝ} {A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n)}
    (hA : A ∈ weightAtLeast p (fun _ : Unit => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ν) :
    wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)
            (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => linearWittForm p n α β) A) ∈
      coeffwiseIdealSubgroup p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β) ν := by
  rw [mem_weightedDegGeOne] at hA
  have hSupport : ∀ a ∈ A.support, wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => linearWittForm p n α β) (monomial a (A.coeff a))) ∈
        coeffwiseIdealSubgroup p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β) ν := by
    intro a ha
    have hResidue := coeffwiseSubgroup_prod_mem (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := constDepth n) (n := n)
      (f := linearWittForm p n α β) a.support
      (fun v => wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) ((linearWittForm p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => coeffwiseSubgroup_pow_mem (additionPullback_coeff_mem v.2) _)
    have hSumFormula : indexWeight p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, coordWeight]
    have heq : wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => linearWittForm p n α β) (monomial a (A.coeff a))) =
        algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) (constDepth n)) (A.coeff a) *
          ∏ v ∈ a.support, wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)
              ((linearWittForm p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine coeffwiseSubgroup_antitone ?_ (coeffwiseSubgroup_mul_mem (mem_coeffwiseSubgroup_of_nonpos (t := 0) le_rfl _) hResidue)
    rw [zero_add, ← hSumFormula]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ hSupport
end linear

theorem derivative_loss_holds : derivativeLossStatement := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) Q ∈
      coeffwiseIdealSubgroup p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β) ν := by
    unfold approximationIdeal at hQ
    refine Submodule.span_induction
      (p := fun x _ => wittAdditionPullback p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) x ∈
        coeffwiseIdealSubgroup p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact additionPullback_eval_mem hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := coeffwiseSubgroup_mul_mem
          (mem_coeffwiseSubgroup_of_nonpos (t := 0) le_rfl (wittAdditionPullback p (constDepth n)
              (PrimeCoordinates.PrimeFieldClosure p) r)) hx
      rwa [zero_add] at h
  rw [diff_eq_coeff_addition_pullback]
  exact approximationIdeal_antitone (by linarith) (mem_coeffwiseSubgroup_iff.1 hcop I)

end ArithBounds.RothTheorem2

end
