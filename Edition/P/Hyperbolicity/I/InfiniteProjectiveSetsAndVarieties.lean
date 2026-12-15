/- Reading edition
Studies vanishing ideals of infinite projective point sets, extracting a minimal infinite
subset with prime homogeneous ideal and finite-type function field, to show such sets
carry a variety of positive transcendence degree.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.InfiniteProjectiveSets

variable {F : Type} [Field F] {M : ℕ}

theorem aeval_smul_of_is_homogeneous12 {L : Type} [CommRing L] [Algebra F L]
    {φ : MvPolynomial (Fin (M + 1)) F} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : L)
    (v : Fin (M + 1) → L) : aeval (c • v) φ = c ^ d * aeval v φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = d := by
    have := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem aeval_scaled_zero_iff_components [Infinite F] (p : MvPolynomial (Fin (M + 1)) F)
    (v : Fin (M + 1) → F) :
    (∀ c : F, aeval (c • v) p = 0) ↔ ∀ d, aeval v (homogeneousComponent d p) = 0 := by
  have hsum : ∀ c : F, aeval (c • v) p = ∑ d ∈ Finset.range (p.totalDegree + 1),
      c ^ d * aeval v (homogeneousComponent d p) := by
    intro c
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      aeval_smul_of_is_homogeneous12 (homogeneousComponent_isHomogeneous d p) c v
  constructor
  · intro h d
    set q : Polynomial F := ∑ e ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (aeval v (homogeneousComponent e p)) * Polynomial.X ^ e with hqDef
    have hq : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have : {x | q.IsRoot x} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, hqDef,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h c, hsum c]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]
      exact Set.infinite_univ
    by_cases hd : d < p.totalDegree + 1
    · have := congrArg (fun q => Polynomial.coeff q d) hq
      simpa [hqDef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hd] using this
    · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
  · intro h c
    rw [hsum c]
    exact Finset.sum_eq_zero fun d _ => by rw [h d, mul_zero]

def vanishingIdeal2 (Q : Set (Projectivization F (Fin (M + 1) → F))) :
    Ideal (MvPolynomial (Fin (M + 1)) F) :=
  ⨅ x ∈ Q, ⨅ c : F, RingHom.ker (aeval (c • x.rep) : MvPolynomial (Fin (M + 1)) F →ₐ[F] F)

theorem mem_vanishingIdeal_iff6 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {p : MvPolynomial (Fin (M + 1)) F} :
    p ∈ vanishingIdeal2 Q ↔ ∀ x ∈ Q, ∀ c : F, aeval (c • x.rep) p = 0 := by
  simp [vanishingIdeal2, Submodule.mem_iInf, RingHom.mem_ker]

theorem homogeneous_mem_vanishingIdeal_iff {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e) :
    g ∈ vanishingIdeal2 Q ↔ ∀ x ∈ Q, aeval x.rep g = 0 := by
  rw [mem_vanishingIdeal_iff6]
  refine ⟨fun h x hx => by simpa using h x hx 1, fun h x hx c => ?_⟩
  rw [aeval_smul_of_is_homogeneous12 hg, h x hx, mul_zero]

theorem homogeneousComponent_mem_vanishingIdeal [Infinite F]
    {Q : Set (Projectivization F (Fin (M + 1) → F))} {p : MvPolynomial (Fin (M + 1)) F}
    (hp : p ∈ vanishingIdeal2 Q) (d : ℕ) : homogeneousComponent d p ∈ vanishingIdeal2 Q := by
  rw [homogeneous_mem_vanishingIdeal_iff (homogeneousComponent_isHomogeneous d p)]
  exact fun x hx => (aeval_scaled_zero_iff_components p x.rep).1 (mem_vanishingIdeal_iff6.1 hp x hx) d

theorem vanishingIdeal_antitone2 {Q Q' : Set (Projectivization F (Fin (M + 1) → F))} (h : Q' ⊆ Q) :
    vanishingIdeal2 Q ≤ vanishingIdeal2 Q' := fun _ hp =>
  mem_vanishingIdeal_iff6.2 fun x hx c => mem_vanishingIdeal_iff6.1 hp x (h hx) c

theorem infinite_field_of_infinite_points {P : Set (Projectivization F (Fin (M + 1) → F))}
    (hP : P.Infinite) : Infinite F := by
  by_contra hF
  rw [not_infinite_iff_finite] at hF
  have : Finite (Projectivization F (Fin (M + 1) → F)) :=
    Finite.of_injective (fun x => x.rep) fun x y h => by
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero :=
          (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1, by rw [one_smul]; exact h.symm⟩
        _ = y := Projectivization.mk_rep y
  exact hP (Set.toFinite P)

theorem exists_infinite_subset_stable_closure (P : Set (Projectivization F (Fin (M + 1) → F))) (hP : P.Infinite) :
    ∃ Q ⊆ P, Q.Infinite ∧ ∀ Q' ⊆ Q, Q'.Infinite → vanishingIdeal2 Q' = vanishingIdeal2 Q := by
  have hN : IsNoetherianRing (MvPolynomial (Fin (M + 1)) F) := inferInstance
  obtain ⟨J, ⟨Q, hQP, hQ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hN
    {J | ∃ Q ⊆ P, Q.Infinite ∧ J = vanishingIdeal2 Q} ⟨_, P, subset_rfl, hP, rfl⟩
  refine ⟨Q, hQP, hQ, fun Q' hQ' hinf => ?_⟩
  by_contra hNonzero
  exact hmax _ ⟨Q', hQ'.trans hQP, hinf, rfl⟩ (lt_of_le_of_ne (vanishingIdeal_antitone2 hQ') (Ne.symm hNonzero))

theorem vanish_all_of_vanish_infinite {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hmax : ∀ Q' ⊆ Q, Q'.Infinite → vanishingIdeal2 Q' = vanishingIdeal2 Q)
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e)
    (h : {x ∈ Q | aeval x.rep g = 0}.Infinite) : ∀ x ∈ Q, aeval x.rep g = 0 := by
  have hmem : g ∈ vanishingIdeal2 {x ∈ Q | aeval x.rep g = 0} :=
    (homogeneous_mem_vanishingIdeal_iff hg).2 fun _ hx => hx.2
  rw [hmax _ (Set.sep_subset _ _) h] at hmem
  exact (homogeneous_mem_vanishingIdeal_iff hg).1 hmem

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem vanishingIdeal_isPrime_of_minimal [Infinite F] {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hQ : Q.Infinite) (hmax : ∀ Q' ⊆ Q, Q'.Infinite → vanishingIdeal2 Q' = vanishingIdeal2 Q) :
    (vanishingIdeal2 Q).IsPrime := by
  have hhom : (vanishingIdeal2 Q).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) F) := by
    intro i r hr
    rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    exact homogeneousComponent_mem_vanishingIdeal hr i
  refine hhom.isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro htop
    obtain ⟨x, hx⟩ := hQ.nonempty
    have h1 : (1 : MvPolynomial (Fin (M + 1)) F) ∈ vanishingIdeal2 Q := htop ▸ Submodule.mem_top
    simpa using (homogeneous_mem_vanishingIdeal_iff (isHomogeneous_one _ _)).1 h1 x hx
  · rintro a b ⟨d₁, ha⟩ ⟨d₂, hb⟩ hab
    rw [mem_homogeneousSubmodule] at ha hb
    have hWitness := (homogeneous_mem_vanishingIdeal_iff (ha.mul hb)).1 hab
    rw [homogeneous_mem_vanishingIdeal_iff ha, homogeneous_mem_vanishingIdeal_iff hb]
    by_cases hA : {x ∈ Q | aeval x.rep a = 0}.Infinite
    · exact Or.inl (vanish_all_of_vanish_infinite hmax ha hA)
    · refine Or.inr (vanish_all_of_vanish_infinite hmax hb ?_)
      have hcov : Q ⊆ {x ∈ Q | aeval x.rep a = 0} ∪ {x ∈ Q | aeval x.rep b = 0} := by
        intro x hx
        have h := hWitness x hx
        rw [map_mul, mul_eq_zero] at h
        rcases h with h | h
        exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
      exact (Set.infinite_union.1 (hQ.mono hcov)).resolve_left hA

def homogenizeAt7 (q : Polynomial F) (i b : Fin (M + 1)) : MvPolynomial (Fin (M + 1)) F :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * X i ^ k * X b ^ (q.natDegree - k)

theorem is_homogeneous_homogenize_at (q : Polynomial F) (i b : Fin (M + 1)) :
    (homogenizeAt7 q i b).IsHomogeneous q.natDegree := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : k + (q.natDegree - k) = q.natDegree := by
    rw [Finset.mem_range] at hk
    omega
  have := ((isHomogeneous_C _ (q.coeff k)).mul ((isHomogeneous_X F i).pow k)).mul
    ((isHomogeneous_X F b).pow (q.natDegree - k))
  convert this using 1
  simp only [zero_add, one_mul]
  omega

theorem aeval_homogenize_at_ratio {L : Type} [Field L] [Algebra F L] (q : Polynomial F) (i b : Fin (M + 1))
    (v : Fin (M + 1) → L) (hb : v b ≠ 0) :
    aeval v (homogenizeAt7 q i b) = v b ^ q.natDegree * Polynomial.aeval (v i / v b) q := by
  rw [homogenizeAt7, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨m, hm⟩ : ∃ m, q.natDegree = k + m := ⟨_, (Nat.add_sub_cancel' hk').symm⟩
  rw [hm, Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem aeval_coord_eq_algebra_map_quotient_mk (V : ImportedProjVariety F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.coord2 p = algebraMap _ V.FracField2 (Ideal.Quotient.mk V.ideal p) := by
  have : (aeval V.coord2 : MvPolynomial (Fin (V.M + 1)) F →ₐ[F] V.FracField2) =
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal) V.FracField2).comp
        (Ideal.Quotient.mkₐ F V.ideal) := by
    ext i
    simp [ImportedProjVariety.coord2]
  rw [this]
  rfl

theorem mem_ideal_iff_aeval_coord_eq_zero (V : ImportedProjVariety F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    p ∈ V.ideal ↔ aeval V.coord2 p = 0 := by
  rw [aeval_coord_eq_algebra_map_quotient_mk, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

abbrev varietyOfVanishingIdeal (Q : Set (Projectivization F (Fin (M + 1) → F))) (hp : (vanishingIdeal2 Q).IsPrime)
    (hh : ∀ p ∈ vanishingIdeal2 Q, ∀ d, homogeneousComponent d p ∈ vanishingIdeal2 Q) (b : Fin (M + 1))
    (hb : X b ∉ vanishingIdeal2 Q) : ImportedProjVariety F where
  M := M
  ideal := vanishingIdeal2 Q
  isPrime := hp
  homogeneous := hh
  relevant := ⟨b, hb⟩

theorem functionField_fg (V : ImportedProjVariety F) : V.functionField2.FG := by
  have hfin : {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord2 i / V.coord2 j}.Finite :=
    (Set.finite_range fun ij : Fin (V.M + 1) × Fin (V.M + 1) => V.coord2 ij.1 / V.coord2 ij.2).subset
      fun _ ⟨i, j, _, hy⟩ => ⟨(i, j), hy.symm⟩
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

theorem exists_trdeg_functionField (V : ImportedProjVariety F) : ∃ n, HasTrdeg2 F V.functionField2 n ∧
    (n = 0 → Algebra.IsAlgebraic F V.functionField2) := by
  have : Algebra.EssFiniteType F V.functionField2 :=
    IntermediateField.essFiniteType_iff.2 (functionField_fg V)
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis F V.functionField2
  refine ⟨s.card, ⟨_, hs.comp_equiv s.equivFin.symm⟩, fun h0 => ?_⟩
  have : IsEmpty s := Finset.isEmpty_coe_sort.2 (Finset.card_eq_zero.1 h0)
  exact hs.isEmpty_iff_isAlgebraic.1 this

theorem finite_of_algebraic_functionField {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hp : (vanishingIdeal2 Q).IsPrime) (hh : ∀ p ∈ vanishingIdeal2 Q, ∀ d, homogeneousComponent d p ∈ vanishingIdeal2 Q)
    (b : Fin (M + 1)) (hb : X b ∉ vanishingIdeal2 Q) (hFinite14 : {x ∈ Q | x.rep b = 0}.Finite)
    (halg : Algebra.IsAlgebraic F (varietyOfVanishingIdeal Q hp hh b hb).functionField2) : Q.Finite := by
  classical
  have hcb : (varietyOfVanishingIdeal Q hp hh b hb).coord2 b ≠ 0 := by
    simpa using (mem_ideal_iff_aeval_coord_eq_zero (varietyOfVanishingIdeal Q hp hh b hb) (X b)).not.1 hb
  let r : Fin (M + 1) → (varietyOfVanishingIdeal Q hp hh b hb).functionField2 := fun i =>
    ⟨(varietyOfVanishingIdeal Q hp hh b hb).coord2 i / (varietyOfVanishingIdeal Q hp hh b hb).coord2 b,
      IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  choose q hqPos2 hqr using fun i => halg.isAlgebraic (r i)
  have hG : ∀ i, homogenizeAt7 (q i) i b ∈ vanishingIdeal2 Q := by
    intro i
    have h := congrArg (IntermediateField.val (varietyOfVanishingIdeal Q hp hh b hb).functionField2) (hqr i)
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h
    refine (mem_ideal_iff_aeval_coord_eq_zero (varietyOfVanishingIdeal Q hp hh b hb) (homogenizeAt7 (q i) i b)).2 ?_
    rw [aeval_homogenize_at_ratio _ _ _ _ hcb]
    exact mul_eq_zero_of_right _ h
  have hRoot5 : ∀ x ∈ Q, x.rep b ≠ 0 → ∀ i, x.rep i / x.rep b ∈ (q i).roots.toFinset := by
    intro x hx hxb i
    have h := (homogeneous_mem_vanishingIdeal_iff (is_homogeneous_homogenize_at _ _ _)).1 (hG i) x hx
    rw [aeval_homogenize_at_ratio _ _ _ _ hxb, mul_eq_zero] at h
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hqPos2 i), Polynomial.IsRoot,
      ← Polynomial.coe_aeval_eq_eval]
    exact h.resolve_left (pow_ne_zero _ hxb)
  have hsub : {x ∈ Q | x.rep b ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x i => x.rep i / x.rep b) ?_ ?_
    · refine (Set.Finite.pi (t := fun i => ((q i).roots.toFinset : Set F))
        fun i => Finset.finite_toSet _).subset ?_
      rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩ i _
      exact hRoot5 x hx hxb i
    · rintro x ⟨_, hxb⟩ y ⟨_, hyb⟩ hxy
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero := by
          refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
            ⟨x.rep b / y.rep b, funext fun i => ?_⟩
          have h := congrFun hxy i
          simp only at h
          rw [div_eq_div_iff hxb hyb] at h
          rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hyb]
          linear_combination -h
        _ = y := Projectivization.mk_rep y
  refine (hFinite14.union hsub).subset fun x hx => ?_
  by_cases h : x.rep b = 0
  exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]

end ArithmeticCore.Hyperbolic2.InfiniteProjectiveSets

namespace ArithmeticCore.Hyperbolic2

open InfiniteProjectiveSets

theorem infinite_projective_set_variety : InfiniteProjectiveSubsetExtraction := by
  intro F _ M P hP
  have := infinite_field_of_infinite_points hP
  obtain ⟨Q, hQP, hQ, hmax⟩ := exists_infinite_subset_stable_closure P hP
  obtain ⟨x₀, hx₀⟩ := hQ.nonempty
  obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
    simpa using Function.ne_iff.1 x₀.rep_nonzero
  have hBAux2 : X b ∉ vanishingIdeal2 Q := fun h => hb (by
    simpa using (homogeneous_mem_vanishingIdeal_iff (isHomogeneous_X F b)).1 h x₀ hx₀)
  have hp := vanishingIdeal_isPrime_of_minimal hQ hmax
  have hh : ∀ p ∈ vanishingIdeal2 Q, ∀ d, homogeneousComponent d p ∈ vanishingIdeal2 Q :=
    fun _ hp d => homogeneousComponent_mem_vanishingIdeal hp d
  have hFinite14 : {x ∈ Q | x.rep b = 0}.Finite := by
    by_contra hinf
    refine hBAux2 ((homogeneous_mem_vanishingIdeal_iff (isHomogeneous_X F b)).2 ?_)
    exact vanish_all_of_vanish_infinite hmax (isHomogeneous_X F b) (by simpa using hinf)
  obtain ⟨n, hStepError, h0⟩ := exists_trdeg_functionField (varietyOfVanishingIdeal Q hp hh b hBAux2)
  refine ⟨varietyOfVanishingIdeal Q hp hh b hBAux2, rfl, n, Q,
    Nat.pos_of_ne_zero fun hn => hQ (finite_of_algebraic_functionField hp hh b hBAux2 hFinite14 (h0 hn)), hStepError, hQP,
    fun g e hg => ⟨?_, vanish_all_of_vanish_infinite hmax hg, hQ⟩⟩
  change _ ↔ rename (fun i : Fin (M + 1) => i) g ∈ vanishingIdeal2 Q
  rw [show (fun i : Fin (M + 1) => i) = id from rfl, rename_id, AlgHom.id_apply]
  exact (homogeneous_mem_vanishingIdeal_iff hg).symm

end ArithmeticCore.Hyperbolic2
