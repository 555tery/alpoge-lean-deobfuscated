/- Reading edition
Grades the Rees algebra by polynomial degree, proves that degree-one elements generate it
over the base ring, and identifies its degree-zero component with that ring.
-/

import Mathlib

open Polynomial

namespace SchemeGeometry

variable {R : Type*} [CommRing R]

private theorem mem_ideal_pow_one (I : Ideal R) {a : R} (ha : a ∈ I) : a ∈ I ^ 1 := by
  rwa [pow_one]

private theorem mem_ideal_pow_zero (I : Ideal R) (r : R) : r ∈ I ^ 0 := by
  rw [pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

noncomputable def reesComponent (I : Ideal R) (n : ℕ) : Submodule R ↥(reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap
    (LinearMap.range (Polynomial.monomial (R := R) n))

theorem mem_rees_component_iff_monomial (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ reesComponent I n ↔ ∃ r ∈ I ^ n, (p : R[X]) = Polynomial.monomial n r := by
  have hmem : p ∈ reesComponent I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨r, hr⟩
    have hp : (p : R[X]).coeff n ∈ I ^ n := (mem_reesAlgebra_iff I _).mp p.2 n
    have hCoeffBound : (Polynomial.monomial n r : R[X]).coeff n = r := by simp
    rw [← hr, hCoeffBound] at hp
    exact ⟨r, hp, hr.symm⟩
  · rintro ⟨r, -, hpr⟩
    exact ⟨r, hpr.symm⟩

theorem mem_rees_component_iff_coeff_zero (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ reesComponent I n ↔ ∀ i, i ≠ n → (p : R[X]).coeff i = 0 := by
  have key : p ∈ reesComponent I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [key]
  constructor
  · rintro ⟨r, hr⟩ i hi
    rw [← hr, Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
  · intro h
    refine ⟨(p : R[X]).coeff n, ?_⟩
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simp
    · simp [Polynomial.coeff_monomial, Ne.symm hi, h i hi]

theorem one_mem_rees_component_zero (I : Ideal R) : (1 : ↥(reesAlgebra I)) ∈ reesComponent I 0 := by
  show ((1 : ↥(reesAlgebra I)) : R[X]) ∈ LinearMap.range (Polynomial.monomial (R := R) 0)
  refine LinearMap.mem_range.2 ⟨1, ?_⟩
  simp

theorem mul_mem_rees_component (I : Ideal R) {m n : ℕ} {p q : ↥(reesAlgebra I)}
    (hp : p ∈ reesComponent I m) (hq : q ∈ reesComponent I n) :
    p * q ∈ reesComponent I (m + n) := by
  have key : ∀ (k : ℕ) (x : ↥(reesAlgebra I)),
      x ∈ reesComponent I k ↔ ∃ r : R, Polynomial.monomial k r = (x : R[X]) :=
    fun _ _ => Iff.rfl
  obtain ⟨a, ha⟩ := (key m p).1 hp
  obtain ⟨b, hb⟩ := (key n q).1 hq
  refine (key (m + n) (p * q)).2 ⟨a * b, ?_⟩
  have hpq : ((p * q : ↥(reesAlgebra I)) : R[X]) = (p : R[X]) * (q : R[X]) := rfl
  rw [hpq, ← ha, ← hb, Polynomial.monomial_mul_monomial]

instance instGradedMonoidReesComponent (I : Ideal R) : SetLike.GradedMonoid (reesComponent I) where
  one_mem := one_mem_rees_component_zero I
  mul_mem := @fun _ _ _ _ hp hq => mul_mem_rees_component I hp hq

theorem rees_component_iSup_indep (I : Ideal R) : iSupIndep (reesComponent I) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have hcoeff : ∀ i, i ≠ n → (p : R[X]).coeff i = 0 :=
    (mem_rees_component_iff_coeff_zero I n p).1 hp
  have hKer : (⨆ (j : ℕ) (_ : j ≠ n), reesComponent I j) ≤
      LinearMap.ker ((Polynomial.lcoeff R n).comp ((reesAlgebra I).val.toLinearMap)) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    have hx' := (mem_rees_component_iff_coeff_zero I j x).1 hx n (Ne.symm hj)
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using hx'
  have hpn : (p : R[X]).coeff n = 0 := by
    have h := hKer hp'
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using h
  have hp0 : (p : R[X]) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using hcoeff i hi
  exact Subtype.ext (by simpa using hp0)

private theorem rees_coeff_mem_ideal_pow (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((p : R[X])).coeff i ∈ I ^ i := p.2 i

private theorem monomial_subtype_mem_rees_component (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    (⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : ↥(reesAlgebra I))
      ∈ reesComponent I n := by
  refine (mem_rees_component_iff_coeff_zero I n _).2 fun i hi => ?_
  show (Polynomial.monomial n r : R[X]).coeff i = 0
  rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]

theorem iSup_rees_component_eq_top (I : Ideal R) : (⨆ n : ℕ, reesComponent I n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have hStandard9 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (rees_coeff_mem_ideal_pow I p i)⟩ : ↥(reesAlgebra I)) :=
    hStandard9 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i
    (monomial_subtype_mem_rees_component I (rees_coeff_mem_ideal_pow I p i))

theorem rees_component_is_internal (I : Ideal R) : DirectSum.IsInternal (reesComponent I) := by
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (reesComponent I)).2
    ⟨rees_component_iSup_indep I, iSup_rees_component_eq_top I⟩

private noncomputable def reesDirectSumEquiv (I : Ideal R) :
    DirectSum ℕ (fun n => ↥(reesComponent I n)) ≃ ↥(reesAlgebra I) :=
  Equiv.ofBijective (DirectSum.coeAddMonoidHom (reesComponent I)) (rees_component_is_internal I)

private theorem rees_decompose_left_inverse (I : Ideal R) :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (reesComponent I))
      ⇑(reesDirectSumEquiv I).symm :=
  fun x => (reesDirectSumEquiv I).apply_symm_apply x

private theorem rees_decompose_right_inverse (I : Ideal R) :
    Function.RightInverse (DirectSum.coeAddMonoidHom (reesComponent I))
      ⇑(reesDirectSumEquiv I).symm :=
  fun x => (reesDirectSumEquiv I).symm_apply_apply x

noncomputable instance instGradedAlgebraReesComponent (I : Ideal R) :
    GradedAlgebra (reesComponent I) where
  __ := instGradedMonoidReesComponent I
  decompose' := ⇑(reesDirectSumEquiv I).symm
  left_inv := rees_decompose_left_inverse I
  right_inv := rees_decompose_right_inverse I

theorem algebra_map_mem_rees_component_zero (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r ∈ reesComponent I 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_rees_component_zero I)

noncomputable def reesMonomial (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ↥(reesAlgebra I) :=
  ⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩

@[simp] theorem coe_rees_monomial (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ((reesMonomial I n r hr : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial n r := rfl

theorem rees_monomial_mem_component (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    reesMonomial I n r hr ∈ reesComponent I n := by
  rw [mem_rees_component_iff_monomial]
  exact ⟨r, hr, coe_rees_monomial I n r hr⟩

noncomputable def reesDegreeOne (I : Ideal R) (a : R) (ha : a ∈ I) : ↥(reesAlgebra I) :=
  reesMonomial I 1 a (mem_ideal_pow_one I ha)

@[simp] theorem coe_rees_degree_one (I : Ideal R) (a : R) (ha : a ∈ I) :
    ((reesDegreeOne I a ha : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 a := rfl

theorem rees_degree_one_mem_component (I : Ideal R) {a : R} (ha : a ∈ I) :
    reesDegreeOne I a ha ∈ reesComponent I 1 :=
  rees_monomial_mem_component I (mem_ideal_pow_one I ha)

noncomputable def reesGenerator (I : Ideal R) (a : ↥I) : ↥(reesAlgebra I) :=
  reesDegreeOne I (a : R) a.2

@[simp] theorem coe_rees_generator (I : Ideal R) (a : ↥I) :
    ((reesGenerator I a : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 (a : R) := rfl

theorem rees_generator_mem_component_one (I : Ideal R) (a : ↥I) : reesGenerator I a ∈ reesComponent I 1 :=
  rees_degree_one_mem_component I a.2

private noncomputable def reesHomogeneousTerm (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ↥(reesAlgebra I) :=
  reesMonomial I i ((p : R[X]).coeff i) (rees_coeff_mem_ideal_pow I p i)

private theorem coe_rees_homogeneous_term (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((reesHomogeneousTerm I p i : ↥(reesAlgebra I)) : R[X])
      = Polynomial.monomial i ((p : R[X]).coeff i) := rfl

private theorem rees_homogeneous_term_mem_component (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    reesHomogeneousTerm I p i ∈ reesComponent I i := by
  refine (mem_rees_component_iff_coeff_zero I i _).2 fun j hj => ?_
  rw [coe_rees_homogeneous_term, Polynomial.coeff_monomial, if_neg (Ne.symm hj)]

private theorem rees_eq_sum_homogeneous_terms (I : Ideal R) (p : ↥(reesAlgebra I)) :
    p = ∑ i ∈ (p : R[X]).support, reesHomogeneousTerm I p i := by
  have hStandard9 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  exact hStandard9 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)

private theorem succ_monomial_mem_generator_span (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ (n + 1) →
      ∀ x : ↥(reesAlgebra I), (x : R[X]) = Polynomial.monomial (n + 1) r →
        x ∈ Ideal.span (Set.range (reesGenerator I)) := by
  intro n
  induction n with
  | zero =>
    intro r hr x hx
    have hr' : r ∈ I := by simpa using hr
    have hxe : x = reesGenerator I ⟨r, hr'⟩ := Subtype.ext (hx.trans rfl)
    rw [hxe]
    exact Ideal.subset_span (Set.mem_range_self _)
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on'
      (C := fun s _ => ∀ x : ↥(reesAlgebra I),
        (x : R[X]) = Polynomial.monomial (n + 1 + 1) s →
          x ∈ Ideal.span (Set.range (reesGenerator I))) ?_ ?_ hr
    · intro m hm a ha x hx
      have hy : reesMonomial I (n + 1) m hm ∈ Ideal.span (Set.range (reesGenerator I)) :=
        ih m hm (reesMonomial I (n + 1) m hm) rfl
      have hCoeffZero38 : ((reesMonomial I (n + 1) m hm * reesGenerator I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
          = Polynomial.monomial (n + 1 + 1) (m * a) := by
        show (Polynomial.monomial (n + 1) m : R[X]) * Polynomial.monomial 1 a
            = Polynomial.monomial (n + 1 + 1) (m * a)
        rw [Polynomial.monomial_mul_monomial]
      have hxe : x = reesMonomial I (n + 1) m hm * reesGenerator I ⟨a, ha⟩ :=
        Subtype.ext (hx.trans hCoeffZero38.symm)
      rw [hxe]
      exact Ideal.mul_mem_right _ _ hy
    · intro s hs t ht hs' ht' x hx
      have hOff2 : s ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact hs
      have htm : t ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact ht
      have hxe : x = reesMonomial I (n + 1 + 1) s hOff2
          + reesMonomial I (n + 1 + 1) t htm := by
        refine Subtype.ext ?_
        show (x : R[X]) = Polynomial.monomial (n + 1 + 1) s + Polynomial.monomial (n + 1 + 1) t
        rw [hx]
        exact map_add (Polynomial.monomial (R := R) (n + 1 + 1)) s t
      rw [hxe]
      exact add_mem (hs' _ rfl) (ht' _ rfl)

theorem rees_irrelevant_le_generator_span (I : Ideal R) :
    (HomogeneousIdeal.irrelevant (reesComponent I)).toIdeal ≤
      Ideal.span (Set.range (reesGenerator I)) := by
  intro p hp
  have hp1 : p ∈ HomogeneousIdeal.irrelevant (reesComponent I) := hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp1
  have hsum : p = ∑ i ∈ (p : R[X]).support, reesHomogeneousTerm I p i := rees_eq_sum_homogeneous_terms I p
  have hMapSum : (GradedRing.proj (reesComponent I) 0)
        (∑ i ∈ (p : R[X]).support, reesHomogeneousTerm I p i)
      = ∑ i ∈ (p : R[X]).support, (GradedRing.proj (reesComponent I) 0) (reesHomogeneousTerm I p i) :=
    map_sum (GradedRing.proj (reesComponent I) 0) (fun i => reesHomogeneousTerm I p i)
      ((p : R[X]).support)
  have hProjSum : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (reesComponent I) 0) (reesHomogeneousTerm I p i) = 0 := by
    rw [← hMapSum, ← hsum]
    exact hp1
  have hSingle : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (reesComponent I) 0) (reesHomogeneousTerm I p i)
      = (GradedRing.proj (reesComponent I) 0) (reesHomogeneousTerm I p 0) := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h0 => ?_)
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne (reesComponent I) (rees_homogeneous_term_mem_component I p i) hi
    · have hc : (p : R[X]).coeff 0 = 0 :=
        not_not.mp (fun h => h0 (Polynomial.mem_support_iff.mpr h))
      have hz : reesHomogeneousTerm I p 0 = 0 := by
        refine Subtype.ext ?_
        show Polynomial.monomial 0 ((p : R[X]).coeff 0) = (0 : R[X])
        rw [hc, map_zero]
      rw [hz, map_zero]
  have hZero : reesHomogeneousTerm I p 0 = 0 := by
    have h1 : (GradedRing.proj (reesComponent I) 0) (reesHomogeneousTerm I p 0) = 0 := by
      rw [← hSingle]
      exact hProjSum
    rw [GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same (reesComponent I) (rees_homogeneous_term_mem_component I p 0)] at h1
    exact h1
  rw [hsum]
  refine sum_mem fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hZero]
    exact zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact succ_monomial_mem_generator_span I k ((p : R[X]).coeff (k + 1))
      (rees_coeff_mem_ideal_pow I p (k + 1)) (reesHomogeneousTerm I p (k + 1))
      (coe_rees_homogeneous_term I p (k + 1))

private theorem exists_monomial_in_generator_adjoin (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ n →
      ∃ x : ↥(reesAlgebra I), x ∈ Algebra.adjoin R (Set.range (reesGenerator I)) ∧
        (x : R[X]) = Polynomial.monomial n r := by
  intro n
  induction n with
  | zero =>
    intro r _
    refine ⟨algebraMap R ↥(reesAlgebra I) r, Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [Polynomial.monomial_zero_left, Polynomial.C_eq_algebraMap]
    rfl
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      obtain ⟨x, hx, hxv⟩ := ih a ha
      refine ⟨x * reesGenerator I ⟨b, hb⟩,
        mul_mem hx (Algebra.subset_adjoin ⟨⟨b, hb⟩, rfl⟩), ?_⟩
      have hcoe : ((x * reesGenerator I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X])
          = (x : R[X]) * ((reesGenerator I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) := rfl
      have hg : ((reesGenerator I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 b := rfl
      rw [hcoe, hxv, hg, Polynomial.monomial_mul_monomial]
    · rintro u v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
      refine ⟨x + y, add_mem hx hy, ?_⟩
      have hCoeEq : ((x + y : ↥(reesAlgebra I)) : R[X]) = (x : R[X]) + (y : R[X]) := rfl
      rw [hCoeEq, hxv, hyv, map_add]

theorem adjoin_rees_generators_eq_top (I : Ideal R) :
    Algebra.adjoin R (Set.range (reesGenerator I)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p => ?_
  have hStandard9 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (rees_coeff_mem_ideal_pow I p i)⟩ : ↥(reesAlgebra I)) :=
    hStandard9 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  refine sum_mem fun i _ => ?_
  obtain ⟨x, hx, hxv⟩ :=
    exists_monomial_in_generator_adjoin I i ((p : R[X]).coeff i)
      (rees_coeff_mem_ideal_pow I p i)
  have hxe : x = (⟨Polynomial.monomial i ((p : R[X]).coeff i),
      reesAlgebra.monomial_mem.mpr (rees_coeff_mem_ideal_pow I p i)⟩ : ↥(reesAlgebra I)) :=
    Subtype.ext hxv
  subst hxe
  exact hx

private theorem exists_succ_monomial_in_generator_span (I : Ideal R) (m : ℕ) (r : R)
    (hr : r ∈ I ^ (m + 1)) :
    ∃ q ∈ Ideal.span (Set.range (reesGenerator I)), (q : R[X]) = Polynomial.monomial (m + 1) r := by
  rw [pow_succ] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro x hx a ha
    refine ⟨reesMonomial I m x hx * reesGenerator I ⟨a, ha⟩,
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)), ?_⟩
    show ((reesMonomial I m x hx : ↥(reesAlgebra I)) : R[X])
        * ((reesGenerator I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x * ((⟨a, ha⟩ : ↥I) : R))
    rw [coe_rees_monomial, coe_rees_generator, Polynomial.monomial_mul_monomial]
  · rintro x y ⟨qx, hEvalQ2, hx⟩ ⟨hReductionAux7, hEvalY, hy⟩
    refine ⟨qx + hReductionAux7, Ideal.add_mem _ hEvalQ2 hEvalY, ?_⟩
    show ((qx : ↥(reesAlgebra I)) : R[X]) + ((hReductionAux7 : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x + y)
    rw [hx, hy, map_add]

theorem rees_monomial_mem_span_of_pos (I : Ideal R) {n : ℕ} (hn : 0 < n) {r : R}
    (hr : r ∈ I ^ n) :
    reesMonomial I n r hr ∈ Ideal.span (Set.range (reesGenerator I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨q, hq, hcoe⟩ := exists_succ_monomial_in_generator_span I m r hr
  have hqBound2 : reesMonomial I (m + 1) r hr = q :=
    Subtype.ext (by
      show Polynomial.monomial (m + 1) r = (q : R[X])
      exact hcoe.symm)
  rw [hqBound2]
  exact hq

noncomputable def idealToReesDegreeOne (I : Ideal R) (a : ↥I) : ↥(reesComponent I 1) :=
  ⟨reesGenerator I a, rees_generator_mem_component_one I a⟩

private theorem ideal_to_rees_degree_one_add (I : Ideal R) (a b : ↥I) :
    idealToReesDegreeOne I (a + b) = idealToReesDegreeOne I a + idealToReesDegreeOne I b := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 1 ((a : R) + (b : R)) : R[X])
      = Polynomial.monomial 1 (a : R) + Polynomial.monomial 1 (b : R)
  rw [map_add]

private theorem ideal_to_rees_degree_one_smul (I : Ideal R) (r : R) (a : ↥I) :
    idealToReesDegreeOne I (r • a) = r • idealToReesDegreeOne I a := by
  have key : (Polynomial.monomial 1 ((r • a : ↥I) : R) : R[X])
      = r • (Polynomial.monomial 1 ((a : ↥I) : R) : R[X]) := by
    simp [Polynomial.smul_monomial]
  exact Subtype.ext (Subtype.ext key)

noncomputable def idealToReesDegreeOneLinearMap (I : Ideal R) : ↥I →ₗ[R] ↥(reesComponent I 1) where
  toFun := idealToReesDegreeOne I
  map_add' := ideal_to_rees_degree_one_add I
  map_smul' := fun r a => ideal_to_rees_degree_one_smul I r a

noncomputable def reesDegreeZeroElement (I : Ideal R) (r : R) : ↥(reesComponent I 0) :=
  ⟨reesMonomial I 0 r (mem_ideal_pow_zero I r),
    rees_monomial_mem_component I (mem_ideal_pow_zero I r)⟩

private theorem rees_degree_zero_element_one (I : Ideal R) : reesDegreeZeroElement I 1 = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (1 : R) : R[X]) = _
  exact Polynomial.monomial_zero_one

private theorem rees_degree_zero_element_mul (I : Ideal R) (r s : R) :
    reesDegreeZeroElement I (r * s) = reesDegreeZeroElement I r * reesDegreeZeroElement I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r * s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) * (Polynomial.monomial 0 s : R[X])
  exact (Polynomial.monomial_mul_monomial 0 0 r s).symm

private theorem rees_degree_zero_element_zero (I : Ideal R) : reesDegreeZeroElement I 0 = 0 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (0 : R) : R[X]) = 0
  rw [map_zero]

private theorem rees_degree_zero_element_add (I : Ideal R) (r s : R) :
    reesDegreeZeroElement I (r + s) = reesDegreeZeroElement I r + reesDegreeZeroElement I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r + s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) + (Polynomial.monomial 0 s : R[X])
  exact map_add (Polynomial.monomial (R := R) 0) r s

noncomputable def reesDegreeZeroHom (I : Ideal R) : R →+* ↥(reesComponent I 0) where
  toFun := reesDegreeZeroElement I
  map_one' := rees_degree_zero_element_one I
  map_mul' := rees_degree_zero_element_mul I
  map_zero' := rees_degree_zero_element_zero I
  map_add' := rees_degree_zero_element_add I

@[simp] theorem coe_rees_degree_zero_hom (I : Ideal R) (r : R) :
    ((reesDegreeZeroHom I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  show (Polynomial.monomial 0 r : R[X]) = Polynomial.C r
  simp

theorem rees_degree_zero_hom_injective (I : Ideal R) :
    Function.Injective (reesDegreeZeroHom I) := by
  intro r s h
  have h1 := congrArg (fun x : ↥(reesComponent I 0) => ((x : ↥(reesAlgebra I)) : R[X])) h
  have h2 : (Polynomial.monomial 0 r : R[X]) = Polynomial.monomial 0 s := h1
  have h3 : (Polynomial.monomial 0 r : R[X]).coeff 0 = (Polynomial.monomial 0 s : R[X]).coeff 0 :=
    congrArg (fun p : R[X] => p.coeff 0) h2
  simpa using h3

theorem rees_degree_zero_hom_surjective (I : Ideal R) :
    Function.Surjective (reesDegreeZeroHom I) := by
  rintro ⟨x, hx⟩
  have hCoeffZero38 : ∀ i, i ≠ 0 → ((x : ↥(reesAlgebra I)) : R[X]).coeff i = 0 :=
    (mem_rees_component_iff_coeff_zero I 0 x).1 hx
  refine ⟨((x : ↥(reesAlgebra I)) : R[X]).coeff 0, Subtype.ext (Subtype.ext ?_)⟩
  show (Polynomial.monomial 0 (((x : ↥(reesAlgebra I)) : R[X]).coeff 0) : R[X])
      = ((x : ↥(reesAlgebra I)) : R[X])
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
    exact (hCoeffZero38 i hi).symm

theorem rees_degree_zero_hom_bijective (I : Ideal R) :
    Function.Bijective (reesDegreeZeroHom I) :=
  ⟨rees_degree_zero_hom_injective I, rees_degree_zero_hom_surjective I⟩

noncomputable def reesDegreeZeroEquiv (I : Ideal R) : R ≃+* ↥(reesComponent I 0) :=
  RingEquiv.ofBijective (reesDegreeZeroHom I) (rees_degree_zero_hom_bijective I)

@[simp] theorem rees_degree_zero_equiv_apply (I : Ideal R) (r : R) :
    reesDegreeZeroEquiv I r = reesDegreeZeroHom I r := rfl

theorem coe_rees_degree_zero_equiv (I : Ideal R) (r : R) :
    ((reesDegreeZeroEquiv I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  simp only [rees_degree_zero_equiv_apply, coe_rees_degree_zero_hom]

end SchemeGeometry
