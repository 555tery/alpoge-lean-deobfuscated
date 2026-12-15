/- Reading edition
Proves surjectivity of positive-degree projective maps and excludes three distinct
singleton fibers in characteristic zero for degree at least two, then studies iterated
preimages.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults

open MvPolynomial ProjectiveDynamics FirstHitGrowth

section Approximation3
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def restrictToLine (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) : Polynomial K :=
  aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)) G

private theorem eval_restrictToLine (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) (t : K) :
    (restrictToLine G u v).eval t = aeval (u + t • v) G := by
  have h := congrArg (fun φ => φ G) (MvPolynomial.comp_aeval
    (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
    ((Polynomial.aeval t).restrictScalars F))
  have hf : (fun e => (Polynomial.aeval t).restrictScalars F
      (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))) = u + t • v := by
    funext e
    change Polynomial.aeval t _ = _
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, mul_comm]
  simp only [AlgHom.coe_comp, Function.comp_apply] at h
  rw [hf] at h
  rw [restrictToLine, ← Polynomial.coe_aeval_eq_eval, ← h]
  rfl

private theorem restrictToLine_degree_and_coeff {G : MvPolynomial (Fin 2) F} {n : ℕ}
    (hG : G.IsHomogeneous n) (u v : Fin 2 → K) :
    (restrictToLine G u v).natDegree ≤ n ∧ (restrictToLine G u v).coeff n = aeval v G := by
  have hl : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).natDegree ≤ 1 := by
    intro e; compute_degree
  have hc : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).coeff 1 = v e := by
    intro e; simp
  have key : ∀ m ∈ G.support, (aeval (fun e => Polynomial.C (u e) + Polynomial.X *
      Polynomial.C (v e)) (monomial m (G.coeff m))).natDegree ≤ n ∧
      (aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
        (monomial m (G.coeff m))).coeff n = aeval v (monomial m (G.coeff m)) := by
    intro m hm
    have hn := hG.degree_eq_sum_deg_support hm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
      Fin.sum_univ_two] at hn
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two,
      Polynomial.algebraMap_apply]
    have hp0 := Polynomial.natDegree_pow_le_of_le (m 0) (hl 0)
    have hp1 := Polynomial.natDegree_pow_le_of_le (m 1) (hl 1)
    refine ⟨?_, ?_⟩
    · rw [hn]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      simpa using Nat.add_le_add hp0 hp1
    · rw [hn, Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
        (by simpa using hp0) (by simpa using hp1)]
      have e0 := Polynomial.coeff_pow_of_natDegree_le (m := m 0) (hl 0)
      have e1 := Polynomial.coeff_pow_of_natDegree_le (m := m 1) (hl 1)
      simp only [mul_one, hc] at e0 e1
      rw [e0, e1]
  have hsum : restrictToLine G u v = ∑ m ∈ G.support, aeval (fun e => Polynomial.C (u e) +
      Polynomial.X * Polynomial.C (v e)) (monomial m (G.coeff m)) := by
    rw [restrictToLine]
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (key m hm).1
  · rw [hsum, Polynomial.finsetSum_coeff]
    conv_rhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m hm => (key m hm).2

end Approximation3

section Points
variable {K : Type} [Field K]

open Classical in
private def projectiveCoordinate2 (x : Fin 2 → K) : Option K := if x 1 = 0 then none else some (x 0 / x 1)

private def projectiveRepresentative : Option K → Fin 2 → K
  | none => ![1, 0]
  | some t => ![t, 1]

private theorem projectiveRepresentative_ne_zero (p : Option K) : projectiveRepresentative p ≠ 0 := by
  intro h
  cases p
  · simpa [projectiveRepresentative] using congrFun h 0
  · simpa [projectiveRepresentative] using congrFun h 1

private theorem coordinate_representative (p : Option K) : projectiveCoordinate2 (projectiveRepresentative p) = p := by
  cases p <;> simp [projectiveCoordinate2, projectiveRepresentative]

private theorem projectiveCoordinate_smul {c : K} (hc : c ≠ 0) (x : Fin 2 → K) :
    projectiveCoordinate2 (c • x) = projectiveCoordinate2 x := by
  by_cases h : x 1 = 0 <;> simp [projectiveCoordinate2, h, hc, mul_div_mul_left]

private theorem exists_smul_representative {x : Fin 2 → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ x = c • projectiveRepresentative (projectiveCoordinate2 x) := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 => hx (funext fun e => by fin_cases e <;> assumption)
    refine ⟨x 0, h0, funext fun e => ?_⟩
    fin_cases e <;> simp [projectiveCoordinate2, projectiveRepresentative, h1]
  · refine ⟨x 1, h1, funext fun e => ?_⟩
    fin_cases e
    · simp [projectiveCoordinate2, projectiveRepresentative, h1, mul_div_cancel₀ _ h1]
    · simp [projectiveCoordinate2, projectiveRepresentative, h1]

private theorem det_representatives_zero_iff (p q : Option K) :
    projectiveDet (projectiveRepresentative p) (projectiveRepresentative q) = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [projectiveDet, projectiveRepresentative, sub_eq_zero]

private theorem coordinate_eq_iff_det_zero {x y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveCoordinate2 x = projectiveCoordinate2 y ↔ projectiveDet x y = 0 := by
  obtain ⟨a, ha, hxa⟩ := exists_smul_representative hx
  obtain ⟨b, hb, hyb⟩ := exists_smul_representative hy
  have : projectiveDet x y = a * b * projectiveDet (projectiveRepresentative (projectiveCoordinate2 x))
      (projectiveRepresentative (projectiveCoordinate2 y)) := by
    conv_lhs => rw [hxa, hyb]
    simp only [projectiveDet, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, mul_eq_zero, mul_eq_zero, det_representatives_zero_iff]
  simp [ha, hb]

private theorem coordinate_eq_some_iff {x : Fin 2 → K} (hx : x ≠ 0) (b : K) :
    projectiveCoordinate2 x = some b ↔ x 0 = b * x 1 := by
  have h := coordinate_eq_iff_det_zero hx (projectiveRepresentative_ne_zero (some b))
  rw [coordinate_representative] at h
  rw [h, projectiveDet, sub_eq_zero]
  simp [projectiveRepresentative, mul_comm]

end Points

namespace ProjectiveDynamics
variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d)

private theorem eval_ne_zero_of_ne_zero {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) : f.applyOverClosure x ≠ 0 :=
  fun h => hx (f.onlyTrivialZero x fun e => congrFun h e)

private theorem eval_smul3 (c : AlgebraicClosure F) (x : Fin 2 → AlgebraicClosure F) :
    f.applyOverClosure (c • x) = c ^ d • f.applyOverClosure x := by
  funext e
  exact SquarefreeHomogeneousForm.aeval_smul_of_homogeneous (f.homogeneous e) c x

private def projectiveMap (p : Option (AlgebraicClosure F)) : Option (AlgebraicClosure F) :=
  projectiveCoordinate2 (f.applyOverClosure (projectiveRepresentative p))

private theorem coordinate_eval {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    projectiveCoordinate2 (f.applyOverClosure x) = f.projectiveMap (projectiveCoordinate2 x) := by
  obtain ⟨c, hc, hxc⟩ := exists_smul_representative hx
  conv_lhs => rw [hxc, eval_smul3, projectiveCoordinate_smul (pow_ne_zero d hc)]
  rfl

private theorem coordinate_iterate_eval {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) (i : ℕ) :
    projectiveCoordinate2 (f.applyOverClosure^[i] x) = f.projectiveMap^[i] (projectiveCoordinate2 x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      f.coordinate_eval (iterate_apply_over_closure_ne_zero f i hx), ih]

private theorem projective_image_eq_iff_det_zero {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0)
    (y : Option (AlgebraicClosure F)) :
    f.projectiveMap (projectiveCoordinate2 x) = y ↔ projectiveDet (f.applyOverClosure x) (projectiveRepresentative y) = 0 := by
  rw [← f.coordinate_eval hx, ← coordinate_eq_iff_det_zero (f.eval_ne_zero_of_ne_zero hx)
    (projectiveRepresentative_ne_zero y), coordinate_representative]

private def fiberPolynomial (w u v : Fin 2 → AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  Polynomial.C (w 1) * restrictToLine (f.form 0) u v - Polynomial.C (w 0) * restrictToLine (f.form 1) u v

private theorem eval_fiberPolynomial (w u v : Fin 2 → AlgebraicClosure F) (t : AlgebraicClosure F) :
    (f.fiberPolynomial w u v).eval t = projectiveDet (f.applyOverClosure (u + t • v)) w := by
  simp only [fiberPolynomial, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    eval_restrictToLine, projectiveDet, applyOverClosure]
  ring

private theorem coeff_fiberPolynomial (w u v : Fin 2 → AlgebraicClosure F) (k : ℕ) :
    (f.fiberPolynomial w u v).coeff k =
      w 1 * (restrictToLine (f.form 0) u v).coeff k - w 0 * (restrictToLine (f.form 1) u v).coeff k := by
  simp [fiberPolynomial]

private theorem natDegree_fiberPolynomial {w u v : Fin 2 → AlgebraicClosure F}
    (h : projectiveDet (f.applyOverClosure v) w ≠ 0) : (f.fiberPolynomial w u v).natDegree = d := by
  have h0 := restrictToLine_degree_and_coeff (f.homogeneous 0) u v
  have h1 := restrictToLine_degree_and_coeff (f.homogeneous 1) u v
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h0.1
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h1.1
  · rw [coeff_fiberPolynomial, h0.2, h1.2]
    convert h using 1
    simp only [projectiveDet, applyOverClosure]
    ring

private theorem projective_map_surjective (hd : d ≠ 0) : Function.Surjective f.projectiveMap := by
  intro y
  have hw := projectiveRepresentative_ne_zero y
  have hn := projectiveRepresentative_ne_zero (none : Option (AlgebraicClosure F))
  by_cases h : projectiveDet (f.applyOverClosure (projectiveRepresentative none)) (projectiveRepresentative y) = 0
  · refine ⟨none, ?_⟩
    rw [← coordinate_representative (none : Option (AlgebraicClosure F))]
    exact (f.projective_image_eq_iff_det_zero hn y).2 h
  · have hdeg := f.natDegree_fiberPolynomial (u := projectiveRepresentative (some 0)) h
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
      (f.fiberPolynomial (projectiveRepresentative y) (projectiveRepresentative (some 0)) (projectiveRepresentative none)) (by
        intro h0
        exact hd (hdeg.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0)))
    refine ⟨some t, ?_⟩
    have hWitness : projectiveRepresentative (some 0) + t • projectiveRepresentative none = projectiveRepresentative (some t) := by
      funext e; fin_cases e <;> simp [projectiveRepresentative]
    rw [Polynomial.IsRoot, eval_fiberPolynomial, hWitness] at ht
    rw [← coordinate_representative (some t)]
    exact (f.projective_image_eq_iff_det_zero (projectiveRepresentative_ne_zero _) y).2 ht

end ProjectiveDynamics

namespace ProjectiveDynamics
variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d)

private theorem eq_linear_power_of_unique_root {K : Type} [Field K] [IsAlgClosed K] {q : Polynomial K} {r : K}
    (h : ∀ t, q.eval t = 0 → t = r) :
    q = Polynomial.C q.leadingCoeff * (Polynomial.X - Polynomial.C r) ^ q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  have hroots : q.roots = Multiset.replicate q.natDegree r := by
    rw [Multiset.eq_replicate]
    exact ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => h b ((Polynomial.mem_roots hq).1 hb)⟩
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q)
    IsAlgClosed.card_roots_eq_natDegree, hroots]
  simp [Multiset.map_replicate, Multiset.prod_replicate]

private theorem no_three_distinct_singleton_fibers [CharZero F] (hd : 2 ≤ d)
    {y₁ y₂ y₃ : Option (AlgebraicClosure F)} (h₁ : HasAtMostOnePreimage f.projectiveMap y₁)
    (h₂ : HasAtMostOnePreimage f.projectiveMap y₂) (h₃ : HasAtMostOnePreimage f.projectiveMap y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  obtain ⟨x₁, hx₁⟩ := f.projective_map_surjective (by omega) y₁
  obtain ⟨x₂, hx₂⟩ := f.projective_map_surjective (by omega) y₂
  set u := projectiveRepresentative x₁
  set v := projectiveRepresentative x₂
  have huv : projectiveDet u v ≠ 0 := by
    rw [Ne, det_representatives_zero_iff]
    rintro rfl
    exact h12 (hx₁.symm.trans hx₂)
  have hDetAux4 : ∀ t s : AlgebraicClosure F,
      projectiveDet (u + t • v) (u + s • v) = (s - t) * projectiveDet u v :=
    fun t s => by simp only [projectiveDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hSAux : ∀ t : AlgebraicClosure F, u + t • v ≠ 0 := by
    intro t h
    apply huv
    have := hDetAux4 t (t + 1)
    rw [h] at this
    simpa [projectiveDet] using this.symm
  have hRoot5 : ∀ (y : Option (AlgebraicClosure F)) (t : AlgebraicClosure F),
      (f.fiberPolynomial (projectiveRepresentative y) u v).eval t = 0 ↔ f.projectiveMap (projectiveCoordinate2 (u + t • v)) = y := by
    intro y t
    rw [eval_fiberPolynomial, f.projective_image_eq_iff_det_zero (hSAux t)]
  have hBase4 : ∀ y, HasAtMostOnePreimage f.projectiveMap y → ∀ t s : AlgebraicClosure F,
      (f.fiberPolynomial (projectiveRepresentative y) u v).eval t = 0 → (f.fiberPolynomial (projectiveRepresentative y) u v).eval s = 0 →
        s = t := by
    intro y hy t s ht hs
    have := (coordinate_eq_iff_det_zero (hSAux t) (hSAux s)).1
      (hy _ _ ((hRoot5 y t).1 ht) ((hRoot5 y s).1 hs))
    rw [hDetAux4] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right huv)
  have hlead : ∀ y, f.projectiveMap x₂ ≠ y → projectiveDet (f.applyOverClosure v) (projectiveRepresentative y) ≠ 0 := by
    intro y hy h
    apply hy
    rw [← coordinate_representative x₂]
    exact (f.projective_image_eq_iff_det_zero (projectiveRepresentative_ne_zero x₂) y).2 h
  have hu : ∀ y, (f.fiberPolynomial (projectiveRepresentative y) u v).eval 0 = 0 ↔ f.projectiveMap x₁ = y := by
    intro y
    rw [hRoot5, zero_smul, add_zero, coordinate_representative]
  have c₁ : (f.fiberPolynomial (projectiveRepresentative y₁) u v).coeff 1 = 0 := by
    have hq := eq_linear_power_of_unique_root (fun t ht => hBase4 y₁ h₁ 0 t ((hu y₁).2 hx₁) ht)
    rw [f.natDegree_fiberPolynomial (hlead y₁ (hx₂.trans_ne (Ne.symm h12))), map_zero, sub_zero] at hq
    rw [hq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show (1 : ℕ) ≠ d by omega]
  have c₂ : (f.fiberPolynomial (projectiveRepresentative y₂) u v).coeff 1 = 0 := by
    by_contra hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f.fiberPolynomial (projectiveRepresentative y₂) u v) fun h0 => hc (by
      rw [Polynomial.eq_C_of_degree_eq_zero h0, Polynomial.coeff_C]; simp)
    have h2 := h₂ _ _ ((hRoot5 y₂ t).1 ht) hx₂
    rw [← coordinate_representative x₂, coordinate_eq_iff_det_zero (hSAux t) (projectiveRepresentative_ne_zero x₂)] at h2
    apply huv
    rw [← h2]
    simp only [projectiveDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    ring
  have hDegreeThree3 := f.natDegree_fiberPolynomial (u := u) (hlead y₃ (hx₂.trans_ne h23))
  have hThirdAux : f.fiberPolynomial (projectiveRepresentative y₃) u v ≠ 0 := fun h => by
    simp [h] at hDegreeThree3; omega
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root (f.fiberPolynomial (projectiveRepresentative y₃) u v) fun h0 => by
    exact (by omega : d ≠ 0) (hDegreeThree3.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0))
  have hTauNonneg : τ ≠ 0 := by
    rintro rfl
    exact h13 (hx₁.symm.trans ((hu y₃).1 hτ))
  have c₃ : (f.fiberPolynomial (projectiveRepresentative y₃) u v).coeff 1 =
      (f.fiberPolynomial (projectiveRepresentative y₃) u v).leadingCoeff * ((-τ) ^ (d - 1) * d) := by
    have hq := eq_linear_power_of_unique_root (fun t ht => hBase4 y₃ h₃ τ t hτ ht)
    rw [hDegreeThree3, sub_eq_add_neg, ← map_neg] at hq
    conv_lhs => rw [hq]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_one_right]
  have c₃' : (f.fiberPolynomial (projectiveRepresentative y₃) u v).coeff 1 ≠ 0 := by
    rw [c₃]
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hThirdAux)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hTauNonneg)) (Nat.cast_ne_zero.2 (by omega)))
  have hrel :
      projectiveDet (projectiveRepresentative y₂) (projectiveRepresentative y₃) * (f.fiberPolynomial
          (projectiveRepresentative y₁) u v).coeff 1 +
      projectiveDet (projectiveRepresentative y₃) (projectiveRepresentative y₁) * (f.fiberPolynomial
          (projectiveRepresentative y₂) u v).coeff 1 +
      projectiveDet (projectiveRepresentative y₁) (projectiveRepresentative y₂) * (f.fiberPolynomial
          (projectiveRepresentative y₃) u v).coeff 1 =
        0 := by
    simp only [coeff_fiberPolynomial, projectiveDet]
    ring
  rw [c₁, c₂, mul_zero, mul_zero, zero_add, zero_add] at hrel
  exact mul_ne_zero (by rw [Ne, det_representatives_zero_iff]; exact h12) c₃' hrel

end ProjectiveDynamics

namespace ProjectiveDynamics
variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d)

private theorem dehomogenized_root_iff_iterate_eq (β : F) (s : ℕ) (t : AlgebraicClosure F) :
    Polynomial.aeval t (dehomogenize4 (f.preimageForm β s)) = 0 ↔
      f.projectiveMap^[s] (some t) = some (algebraMap F _ β) := by
  have hWitness : projectiveRepresentative (some t) ≠ 0 := projectiveRepresentative_ne_zero _
  rw [aeval_dehomogenize_one2, ← coordinate_representative (some t), ← f.coordinate_iterate_eval hWitness,
    coordinate_eq_some_iff (iterate_apply_over_closure_ne_zero f s hWitness), ← aeval_iterate_forms f]
  simp [preimageForm, projectiveRepresentative, sub_eq_zero]

end ProjectiveDynamics

private theorem coprime_of_distinct_minpolys {F K : Type} [Field F] [Field K] [Algebra F K] {t t' : K}
    (ht : IsIntegral F t) (ht' : IsIntegral F t') (h : minpoly F t ≠ minpoly F t') :
    IsCoprime (minpoly F t) (minpoly F t') :=
  (Irreducible.coprime_iff_not_dvd (minpoly.irreducible ht)).2 fun hd =>
    h (Polynomial.eq_of_monic_of_associated (minpoly.monic ht) (minpoly.monic ht')
      ((minpoly.irreducible ht).associated_of_dvd (minpoly.irreducible ht') hd))

namespace HomogeneousMap

theorem iterated_preimages_of_level_set_bound : NewFactorFromPreimageGrowth := by
  intro hLevelAux F _ _ d f β hd hIdentity
  classical
  have hInnerBound : ∃ γ, f.projectiveMap^[2] γ = some (algebraMap F _ β) ∧
      γ ≠ some (algebraMap F _ β) := by
    obtain ⟨γ, hGamma, hγ, hNonzero⟩ := hIdentity
    refine ⟨projectiveCoordinate2 γ, ?_, ?_⟩
    · rw [← f.coordinate_iterate_eval hGamma,
        coordinate_eq_some_iff (iterate_apply_over_closure_ne_zero f 2 hGamma)]
      exact hγ
    · rwa [Ne, coordinate_eq_some_iff hGamma]
  obtain ⟨i, hi, S, hS, hcard⟩ := hLevelAux _ f.projectiveMap _ (f.projective_map_surjective (by omega))
    (fun _ _ _ => f.no_three_distinct_singleton_fibers hd) hInnerBound 6
  set T := S.preimage some (Option.some_injective _).injOn
  have hT : ∀ t ∈ T, FirstHitOutsideOrbit f.projectiveMap (some (algebraMap F _ β)) i (some t) :=
    fun t ht => hS _ (Finset.mem_preimage.1 ht)
  have hTcard : 5 ≤ T.card := by
    have hsub : S ⊆ insert none (T.image some) := by
      intro p hp
      cases p with
      | none => simp
      | some t => simp [T, hp]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at this
    omega
  have hint : ∀ t : AlgebraicClosure F, IsIntegral F t := fun t => Algebra.IsIntegral.isIntegral t
  have hRoot5 : ∀ t ∈ T, Polynomial.aeval t (dehomogenize4 (f.preimageForm β i)) = 0 :=
    fun t ht => (f.dehomogenized_root_iff_iterate_eq β i t).2 (hT t ht).1
  have hmonic : ∀ q ∈ T.image (minpoly F), q.Monic := by
    intro q hq
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.monic (hint t)
  have hcop : (↑(T.image (minpoly F)) : Set (Polynomial F)).Pairwise
      (Function.onFun IsCoprime id) := by
    intro q hq q' hq' hNonzero
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hq'
    exact coprime_of_distinct_minpolys (hint t) (hint t') hNonzero
  have hg : (∏ q ∈ T.image (minpoly F), q).Monic := Polynomial.monic_prod_of_monic _ _ hmonic
  refine ⟨i, by omega, ∏ q ∈ T.image (minpoly F), q, ?_, hg, ?_, ?_, ?_⟩
  · refine hTcard.trans ?_
    have hsub : T ⊆ (Polynomial.map (algebraMap F (AlgebraicClosure F))
        (∏ q ∈ T.image (minpoly F), q)).roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hg.map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ ht) (minpoly.aeval F t)
    refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
    exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · refine Polynomial.separable_prod' (fun q hq q' hq' hNonzero => hcop hq hq' hNonzero) fun q hq => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact (minpoly.irreducible (hint t)).separable
  · refine Finset.prod_dvd_of_coprime hcop fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.dvd F t (hRoot5 t ht)
  · intro s hs
    refine IsCoprime.prod_left fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine (Irreducible.coprime_iff_not_dvd (minpoly.irreducible (hint t))).2 fun hdvd => ?_
    exact (hT t ht).2.1 s hs ((f.dehomogenized_root_iff_iterate_eq β s t).1
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval F t)))

end HomogeneousMap

end ArithmeticResults
