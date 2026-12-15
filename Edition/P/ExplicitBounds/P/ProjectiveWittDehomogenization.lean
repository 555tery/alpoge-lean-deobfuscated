/- Reading edition
Controls weights and derivatives under dehomogenization and derives a bounded
representation of a nonzero Frobenius lift by derivatives of a Witt coordinate polynomial.
-/

import P.ExplicitBounds.W.WittPerturbationWeightFiltration
import P.ExplicitBounds.W.WittHomogenizationOverDomains

noncomputable section

namespace ArithBounds.WittPerturbations
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open Construction6 (TruncWittPoly wittToolkit)

section weights
variable {p : ℕ} [Fact p.Prime]

private theorem weight_mul_left {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, mul_left_comm]

theorem perturbation_weight_le_of_index_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : WittMultiIndex fun _ : ι => n}
    {c : ℕ} (h : indexWeight p 1 a ≤ c) : Finsupp.weight (wittCoordWeight3 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  exact_mod_cast (index_weight_le_iff_weight_le_scaled hn a c).1 h

theorem index_weight_le_of_perturbation_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : WittMultiIndex fun _ : ι => n}
    {c : ℕ} (h : Finsupp.weight (wittCoordWeight3 p) a ≤ c * (p : ℤ) ^ (n - 1)) : indexWeight p 1 a ≤ c :=
  (index_weight_le_iff_weight_le_scaled hn a c).2 (by exact_mod_cast h)

end weights

section affine
variable {p : ℕ} {K : Type} [Field K] {s n : ℕ}

variable (K s n) in
private abbrev ProjectiveWittPolynomial : Type := CoordPolynomial (TruncWittPoly K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
private abbrev negativePerturbationFiltration : WittAuxiliary.Filtration2 (ProjectiveWittPolynomial K s n) :=
  WittAuxiliary.weightFiltration2 _ fun v => -wittCoordWeight3 p v

variable (p s n) in
private def affineCoordWeight (v : CoordIndex fun _ : Option (Fin s) => n) : ℤ :=
  if v.1.1 = none then 0 else wittCoordWeight3 p v

variable (p K s n) in
private abbrev projectiveCoeffFiltration : WittAuxiliary.Filtration2 (ProjectiveWittPolynomial K s n) :=
  coeffFiltration (WittAuxiliary.weightFiltration2 K (wittCoordWeight3 p)) (-Finsupp.weight (affineCoordWeight p s n))

variable (K s) in
def dehomogenizeNone : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X

private theorem support_weight_ge_neg_filtration {f : ProjectiveWittPolynomial K s n} {x : ℤ}
    (hf : f ∈ (negativePerturbationFiltration p K s n).F x) {a : WittMultiIndex fun _ : Option (Fin s) => n}
    (ha : a ∈ f.support) : -x ≤ Finsupp.weight (wittCoordWeight3 p) a := by
  have h := WittAuxiliary.mem_weightFiltration_iff.1 hf a ha
  have := weight_mul_left (-1) (wittCoordWeight3 p) a
  simp only [neg_one_mul] at this
  rw [this] at h
  linarith

private theorem constant_mem_negative_filtration (c : K) :
    algebraMap K (ProjectiveWittPolynomial K s n) c ∈ (negativePerturbationFiltration p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WittAuxiliary.C_mem_weightFiltration _ _

private theorem constant_mem_projective_filtration (c : K) :
    algebraMap K (ProjectiveWittPolynomial K s n) c ∈ (projectiveCoeffFiltration p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact const_mem_coeff_filtration _ (WittAuxiliary.C_mem_weightFiltration _ _)

private theorem embedded_weight_nonneg (a : WittMultiIndex fun _ : Option (Fin s) => n) :
    0 ≤ Finsupp.weight (affineCoordWeight p s n) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  unfold affineCoordWeight wittCoordWeight3
  split_ifs <;> positivity

variable [Fact p.Prime]

variable (p K s n) in
def wittVariablesWithOne : CoordinateFamily p (Option (Fin s)) (TruncWittPoly K n (Fin s)) :=
    fun o => o.elim 1 (wittVariables p _ K)

omit [Fact p.Prime] in
private theorem mem_negative_filtration_zero (f : ProjectiveWittPolynomial K s n) :
    f ∈ (negativePerturbationFiltration p K s n).F 0 := by
  refine WittAuxiliary.mem_weightFiltration_iff.2 fun a _ => ?_
  have := weight_mul_left (-1) (wittCoordWeight3 p) a
  simp only [neg_one_mul] at this
  rw [this]
  linarith [witt_weight_nonneg (p := p) a]

omit [Fact p.Prime] in
private theorem projective_variable_degree_neg_one (o : Option (Fin s)) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (negativePerturbationFiltration p K s n) (-1) m (wittVariables p _ (TruncWittPoly K n (Fin s)) o) :=
  witt_variables_degree_bound_of_X_mem _ o m fun v _ => by
    rw [neg_one_mul]
    exact WittAuxiliary.X_mem_weightFiltration _ v

omit [Fact p.Prime] in
private theorem homogenizing_variable_degree_zero (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (projectiveCoeffFiltration p K s n) 0 m (wittVariables p _ (TruncWittPoly K n (Fin s)) none) :=
  witt_variables_degree_bound_of_X_mem _ none m fun v hWitness => X_mem_coeff_filtration v (by simp [Finsupp.weight_single,
      affineCoordWeight, hWitness])

omit [Fact p.Prime] in
private theorem affine_variable_degree_one (l : Fin s) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (projectiveCoeffFiltration p K s n) 1 m (wittVariables p _ (TruncWittPoly K n (Fin s)) (some l)) :=
  witt_variables_degree_bound_of_X_mem _ (some l) m fun v hWitness => X_mem_coeff_filtration v
    (by simp [Finsupp.weight_single, affineCoordWeight, hWitness, wittCoordWeight3])

private theorem witt_degree_bound_map_const_zero (w : WittVector p (TruncWittPoly K n (Fin s))) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (negativePerturbationFiltration p K s n) 0 m
      (WittVector.map (C : TruncWittPoly K n (Fin s) →+* ProjectiveWittPolynomial K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittAuxiliary.C_mem_weightFiltration _ _

private theorem mapped_affine_variable_degree_one (l : Fin s) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (projectiveCoeffFiltration p K s n) 1 m
      (WittVector.map (C : TruncWittPoly K n (Fin s) →+* ProjectiveWittPolynomial K s n) (wittVariables p _ K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine const_mem_coeff_filtration _ ?_
  by_cases hj : j < n
  · have hc : (wittVariables p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [wittVariables, hj]
    rw [hc]
    exact WittAuxiliary.X_mem_weightFiltration (wittCoordWeight3 p) _
  · have hc : (wittVariables p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [wittVariables, hj]
    rw [hc]
    exact zero_mem _

theorem projective_eval_preserves_weight_bound (hn : 0 < n) {A : TruncWittPoly K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ weightAtMost p _ K 1 c) : ev K _ (wittVariablesWithOne p K s n) A ∈ weightAtMost p _ K 1 c := by
  refine mem_weight_at_most_of_mem_filtration2 hn ?_ le_rfl
  unfold ev
  refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ (WittAuxiliary.weightFiltration_monotone _) (fun a =>
      ?_) (wittCoordWeight3 p) _ _ A (fun v _ => ?_)
    fun a ha => perturbation_weight_le_of_index_le hn (mem_weightAtMost_iff.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WittAuxiliary.C_mem_weightFiltration _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      change (1 : WittVector p (TruncWittPoly K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WittAuxiliary.weightFiltration_monotone _ (by simp [wittCoordWeight3]) (WittAuxiliary.weightFiltration2 K
            (wittCoordWeight3 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      change (wittVariables p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (wittVariables p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [wittVariables, hj]
      rw [hc]
      exact WittAuxiliary.X_mem_weightFiltration (wittCoordWeight3 p) _

theorem projective_eval_frobenius_lift (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (wittVariablesWithOne p K s n) (wittFrobeniusSubstitution p (fun _ : Option (Fin s) => n) K f) =
      wittFrobeniusSubstitution p (fun _ : Fin s => n) K (dehomogenizeNone K s f) := by
  have h : (ev K _ (wittVariablesWithOne p K s n)).comp (wittFrobeniusSubstitution p (fun _ : Option (Fin s) => n) K) =
      (wittFrobeniusSubstitution p (fun _ : Fin s => n) K).comp (dehomogenizeNone K s) := by
    refine algHom_ext fun o => ?_
    have hWitness : (wittVariables p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (PolynomialElimination.map_const_bot (fun _ => hn) o) :=
      PolynomialElimination.witt_variable_coeff_of_lt (p := p) (A := K) (PolynomialElimination.map_const_bot (fun _ => hn) o)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, map_pow, hWitness, ev_X]
    cases o <;> simp [PolynomialElimination.map_const_bot, wittVariablesWithOne, dehomogenizeNone, wittFrobeniusSubstitution]
  exact DFunLike.congr_fun h f

private theorem dehomogenize_eq_aeval_one (f : MvPolynomial (Option (Fin s)) K) :
    dehomogenizeNone K s f =
      Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : dehomogenizeNone K s =
      ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars
        K).comp (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [dehomogenizeNone, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

private theorem coeff_dehomogenize_eq_sum (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (dehomogenizeNone K s f).coeff m =
      ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [dehomogenize_eq_aeval_one, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

private theorem weight_option_elim (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fintype.sum_option, Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem dehomogenize_ne_zero_of_homogeneous {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) : dehomogenizeNone K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (dehomogenizeNone K s f).coeff a.some = 0 := by simp [hz]
  rw [coeff_dehomogenize_eq_sum, Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra hNonzero
    have h1 := hf hNonzero
    have h2 := hf ha
    rw [← hae, weight_option_elim] at h2
    rw [weight_option_elim] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot]
    simp

theorem total_degree_dehomogenize_le {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : (dehomogenizeNone K s f).totalDegree ≤ δ := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (coeff_dehomogenize_eq_sum f m ▸ mem_support_iff.1 hm)
  have h1 := hf hi
  rw [weight_option_elim] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem projective_derivative_expansion {k : ℕ} {Q : TruncWittPoly K n (Fin s)}
    {Qs : TruncWittPoly K n (Option (Fin s))}
    (hUniversalWittIdentity : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : CoordinateFamily p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
        (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : WittMultiIndex fun _ : Option (Fin s) => n) :
    ∃ (t : Finset (WittMultiIndex fun _ : Fin s => n))
      (c : (WittMultiIndex fun _ : Fin s => n) → TruncWittPoly K n (Fin s)),
      ev K _ (wittVariablesWithOne p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (wittCoordWeight3 p) J ≤ Finsupp.weight (wittCoordWeight3 p) I ∧
        c J ∈ (WittAuxiliary.weightFiltration2 K (wittCoordWeight3 p)).F (Finsupp.weight (wittCoordWeight3 p) J) := by
  classical
  obtain ⟨M, hI⟩ : ∃ M : ℕ, Finsupp.weight (wittCoordWeight3 p) I < M + 1 :=
    ⟨(Finsupp.weight (wittCoordWeight3 p) I).toNat, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : CoordinateFamily p (Option (Fin s)) (ProjectiveWittPolynomial K s n), e = wittVariables p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : CoordinateFamily p (Fin s) (ProjectiveWittPolynomial K s n), z =
      CoordinateFamily.map C (wittVariables p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (ProjectiveWittPolynomial K s n),
      u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (ProjectiveWittPolynomial K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : CoordinateFamily p (Fin s) (ProjectiveWittPolynomial K s n),
      y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, hPtSpec⟩ : ∃ pt : CoordinateFamily p (Option (Fin s)) (ProjectiveWittPolynomial K s n),
      pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (negativePerturbationFiltration p K s n).F := WittAuxiliary.weightFiltration_monotone _
  have he1 (o) : WittAuxiliary.HasWittDegreeBound (negativePerturbationFiltration p K s n) (-1) (n - 1) (e o) :=
      he ▸ projective_variable_degree_neg_one o _
  have hZWittDegreeBound (j) : WittAuxiliary.HasWittDegreeBound (negativePerturbationFiltration p K s n) 0 (n -
      1) (z j) := hz ▸ witt_degree_bound_map_const_zero _ _
  have hENoneWittDegreeBound : WittAuxiliary.HasWittDegreeBound (projectiveCoeffFiltration p K s n) 0 (n - 1) (e none) :=
      he ▸ homogenizing_variable_degree_zero _
  have hESomeWittDegreeBound (j) : WittAuxiliary.HasWittDegreeBound (projectiveCoeffFiltration p K s n) 1 (n - 1) (e (some j)) :=
    he ▸ affine_variable_degree_one j _
  have hzJ (j) : WittAuxiliary.HasWittDegreeBound (projectiveCoeffFiltration p K s n) 1 (n - 1) (z j) :=
      hz ▸ mapped_affine_variable_degree_one j _
  have hu1 : WittAuxiliary.HasWittDegreeBound (negativePerturbationFiltration p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun i _ => WittAuxiliary.HasWittDegreeBound.mono m1 ((he1 none).neg2.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WittAuxiliary.HasWittDegreeBound (negativePerturbationFiltration p K s n) 0 (n - 1) u := by
    have h := (WittAuxiliary.HasWittDegreeBound.one2 (Φ := negativePerturbationFiltration p K s n) (m := n - 1)).add
      (hu1.mono m1 (by norm_num))
    rwa [add_sub_cancel] at h
  have hUWittDegreeBound : WittAuxiliary.HasWittDegreeBound (projectiveCoeffFiltration p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WittAuxiliary.HasWittDegreeBound.sum2 fun i _ => (hENoneWittDegreeBound.neg2.pow i).of_eq2 (mul_zero _)
  have hxJ : WittAuxiliary.HasWittDegreeBound (projectiveCoeffFiltration p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WittAuxiliary.HasWittDegreeBound.one2 (Φ := projectiveCoeffFiltration p K s n) (m := n - 1)).add hENoneWittDegreeBound
  have hDiffNegWittDegreeBound (j) : WittAuxiliary.HasWittDegreeBound (negativePerturbationFiltration p K s n)
      (-1) (n - 1) ((y - z) j) := by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((hZWittDegreeBound j).mul hu1).of_eq2 (by norm_num)).add
      (((he1 (some j)).mul hu0).of_eq2 (by norm_num))
  have hDiffPosWittDegreeBound (j) : WittAuxiliary.HasWittDegreeBound (projectiveCoeffFiltration p K s n) 1 (n - 1) ((y - z) j) := by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (hESomeWittDegreeBound j)).mul hUWittDegreeBound).of_eq2 (add_zero _)).add (hzJ j).neg2
  have hUMulXEq : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx, ← sub_neg_eq_add 1 (e none)]
    exact geom_sum_mul_neg (-e none) (M + 1)
  obtain ⟨d, hd⟩ : ∃ d : CoordinateFamily p (Option (Fin s)) (ProjectiveWittPolynomial K s n),
      d = CoordinateFamily.map C (wittVariablesWithOne p K s n) + e - pt := ⟨_, rfl⟩
  have hDWittDegreeBound (o) : WittAuxiliary.HasWittDegreeBound (negativePerturbationFiltration p K s n) (-((M + 1 :
      ℕ) : ℤ)) (n - 1) (d o) := by
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, hPtSpec, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, CoordinateFamily.map,
          wittVariablesWithOne, map_one]
        ring
      rw [h0]
      exact WittAuxiliary.HasWittDegreeBound.topPath
    | some j =>
      have hMapSomeEqZ : CoordinateFamily.map C (wittVariablesWithOne p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, hPtSpec, Pi.sub_apply, Pi.add_apply, Option.elim_some, hMapSomeEqZ, hy]
        linear_combination (-(z j + e (some j))) * hUMulXEq
      rw [h0]
      exact (((hZWittDegreeBound j).add ((he1 (some j)).mono m1 (by norm_num))).mul
        ((he1 none).neg2.pow (M + 1))).of_eq2 (by push_cast; ring)
  have h1 : ev K _ (wittVariablesWithOne p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = CoordinateFamily.map C (wittVariablesWithOne p K s n) + e := by rw [hd]; abel
    rw [hs, he, coeff_ev_add_witt_variables_eq_ev_D]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hEvalMonomialOne : ev K _ d (monomial (0 : WittMultiIndex fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev]
    rw [ev_add_taylor pt d Qs (Finset.subset_insert 0 _),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), D_zero,
      Module.End.one_apply, hEvalMonomialOne, mul_one]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_eq_left]
    have hmem : (∑ J ∈ (insert 0 (wittAdditionPullback p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈
          (negativePerturbationFiltration p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J hIndexJ => ?_
      have hm := ev_monomial_one_mem_filtration _ m1 constant_mem_negative_filtration hDWittDegreeBound J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (wittCoordWeight3 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := one_le_witt_weight_of_ne_zero (p := p) (Finset.ne_of_mem_erase hIndexJ)
        nlinarith
      simpa using (negativePerturbationFiltration p K s n).mul
        (mem_negative_filtration_zero (ev K _ pt (D p K J Qs))) (m1 hle hm)
    by_contra hNonzero
    have := support_weight_ge_neg_filtration hmem (mem_support_iff.2 hNonzero)
    push_cast at this hI
    omega
  have h4 : ev K _ y Q =
      ∑ J ∈ (wittAdditionPullback p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    conv_lhs => rw [← add_sub_cancel z y]
    rw [ev_add_taylor z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, ev_map_const, ev_witt_variables]
  refine ⟨(wittAdditionPullback p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, hPtSpec, hUniversalWittIdentity, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have hCoeffPowMemZero : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (projectiveCoeffFiltration p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (projectiveCoeffFiltration p K s n).F 0 := by simpa using hxJ 0 (Nat.zero_le _)
      simpa using WittAuxiliary.Filtration2.pow _ (WittAuxiliary.Filtration2.pow _ h0 (p ^ (n - 1))) (n * k)
    have hJAux := ev_monomial_one_mem_filtration _ (coeff_filtration_mono (WittAuxiliary.weightFiltration_monotone _) _)
      constant_mem_projective_filtration hDiffPosWittDegreeBound J
    have hJBound := ev_monomial_one_mem_filtration _ m1 constant_mem_negative_filtration hDiffNegWittDegreeBound J
    have hProductMem := (projectiveCoeffFiltration p K s n).mul hCoeffPowMemZero hJAux
    have hCoeffPowMulMem := (negativePerturbationFiltration p K s n).mul
      (mem_negative_filtration_zero ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) hJBound
    refine ⟨by linarith [support_weight_ge_neg_filtration hCoeffPowMulMem (mem_support_iff.2 hc)], ?_⟩
    refine WittAuxiliary.weightFiltration_monotone _ ?_ (mem_coeff_filtration_iff2.1 hProductMem I)
    have := embedded_weight_nonneg (p := p) I
    simp only [AddMonoidHom.neg_apply]
    linarith

end affine

theorem exists_bounded_affine_derivative_sum (jump_iterate_property : wittToolkit) (s n k : ℕ) (hn : 0 < n) :
    ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : TruncWittPoly K n (Fin s)), Q ≠ 0 →
        Q ∈ weightAtMost p _ K 1 k →
        ∃ (m : ℕ) (J : Fin m → WittMultiIndex fun _ : Fin s => n) (A : Fin m → TruncWittPoly K n (Fin s))
          (h : MvPolynomial (Fin s) K), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          wittFrobeniusSubstitution p _ K h = ∑ i, A i * D p K (J i) Q ∧
          ∀ i, indexWeight p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weightAtMost p _ K 1 e := by
  obtain ⟨κ, hκ⟩ := exists_bounded_homogeneous_lift ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q hQNeZero hQCondition => ?_⟩
  classical
  obtain ⟨Qs, hQsBound, hUniversalWittIdentity⟩ := homogenizeWittPoly jump_iterate_property p K (Fin s) n k Q hn hQCondition
  have hEvalQsEqQ : ev K _ (wittVariablesWithOne p K s n) Qs = Q := by
    have h := hUniversalWittIdentity (TruncWittPoly K n (Fin s)) 1 (wittVariables p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_witt_variables] at h
    exact h
  have hQsNeZero : Qs ≠ 0 := fun h => hQNeZero (by rw [← hEvalQsEqQ, h, map_zero])
  obtain ⟨h, δ, hDeltaBound, hhom, hDeltaLeKappa, hDFamily⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K
    (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) hQsNeZero hQsBound le_rfl
  have hHomFamilyBound := mem_span_derivative_products hQsBound (homogeneous_lift_exactWeight (fun _ => hn) hhom) hDFamily
  set G : Set (TruncWittPoly K n (Fin s)) := {x | ∃ J : WittMultiIndex fun _ : Fin s => n,
      indexWeight p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weightAtMost p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q}
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  have key (I : WittMultiIndex fun _ : Option (Fin s) => n)
      (hI : indexWeight p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ)) (A)
      (hA : A ∈ weightAtMost p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ)) :
      ev K _ (wittVariablesWithOne p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    have hw := perturbation_weight_le_of_index_le (p := p) (c := 2 * ((s + 1) * (n - 1))) hn (by exact_mod_cast hI)
    obtain ⟨t, c, hSumExpansion, hc⟩ := projective_derivative_expansion (k := k) hUniversalWittIdentity I
    rw [map_mul, hSumExpansion, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hCoeffZero14 : c J = 0
    · simp [hCoeffZero14]
    obtain ⟨hJI, hcF⟩ := hc J hCoeffZero14
    have hA' : A ∈ weightAtMost p _ K 1 (κ : ℝ) :=
      mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hA a ha).trans (by exact_mod_cast hDeltaLeKappa)
    have h2 := mul_mem_weightAtMost (mem_weight_at_most_of_mem_filtration2 hn hcF (hJI.trans hw))
        (projective_eval_preserves_weight_bound hn hA')
    refine Submodule.subset_span ⟨J, (index_weight_le_of_perturbation_le hn (hJI.trans hw)).trans
      (by exact_mod_cast hc0), c J * ev K _ (wittVariablesWithOne p K s n) A,
      mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : wittFrobeniusSubstitution p (fun _ : Fin s => n) K (dehomogenizeNone K s h) ∈ Submodule.span K G := by
    rw [← projective_eval_frobenius_lift hn]
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (wittVariablesWithOne p K s n)).toLinearMap)).2 ?_ hHomFamilyBound
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  choose J hIndexJ A hA hgA using fun i => (g i).2
  refine ⟨m, J, fun i => f i • A i, dehomogenizeNone K s h, dehomogenize_ne_zero_of_homogeneous hhom hDeltaBound,
    (total_degree_dehomogenize_le hhom).trans (hDeltaLeKappa.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hIndexJ i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, smul_mul_assoc]

end ArithBounds.WittPerturbations
