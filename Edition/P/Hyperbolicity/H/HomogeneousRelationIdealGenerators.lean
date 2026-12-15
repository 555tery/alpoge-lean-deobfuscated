/- Reading edition
Defines homogeneous polynomial relations of a point, finds finitely many generators,
describes the dehomogenized kernel, and clears the dehomogenizing relation X_b − 1 by a
nonvanishing multiplier.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds

namespace ArithmeticCore.Hyperbolic2.JacobianRankCriterion

open MvPolynomial

variable {k : Type} [Field k] {N : ℕ}

def homogeneousRelations2 {K : Type} [CommRing K] [Algebra k K] (x : Fin N → K) :
    Set (MvPolynomial (Fin N) k) :=
  {G | (∃ e, G.IsHomogeneous e) ∧ aeval x G = 0}

theorem exists_finite_homogeneous_generators3 {K : Type} [CommRing K] [Algebra k K] (x : Fin N → K) :
    ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin N) k), (∀ j, G j ∈ homogeneousRelations2 x) ∧
      Ideal.span (Set.range G) = Ideal.span (homogeneousRelations2 (k := k) x) := by
  classical
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Ideal.span (homogeneousRelations2 (k := k) x))
  have hfin : ∀ t ∈ T, ∃ U : Finset (MvPolynomial (Fin N) k),
      (U : Set _) ⊆ homogeneousRelations2 (k := k) x ∧ t ∈ Ideal.span (U : Set _) := fun t ht =>
    Submodule.mem_span_finite_of_mem_span
      (by change t ∈ Ideal.span _; rw [← hT]; exact Submodule.subset_span ht)
  choose U hUS hUt using hfin
  set W : Set (MvPolynomial (Fin N) k) := ⋃ t : T, (U t.1 t.2 : Set _)
  have hScale : W ⊆ homogeneousRelations2 (k := k) x := Set.iUnion_subset fun t => hUS t.1 t.2
  have hFinite4 : W.Finite := Set.finite_iUnion fun t => Finset.finite_toSet _
  obtain ⟨r, G, hG⟩ := hFinite4.fin_embedding
  refine ⟨r, G, fun j => hScale (by rw [← hG]; exact ⟨j, rfl⟩), ?_⟩
  rw [hG]
  refine le_antisymm (Ideal.span_mono hScale) ?_
  have hApproximation : ∀ t ∈ T, t ∈ Ideal.span W := fun t ht =>
    Ideal.span_mono (Set.subset_iUnion_of_subset (⟨t, ht⟩ : T) subset_rfl) (hUt t ht)
  calc Ideal.span (homogeneousRelations2 x) = Submodule.span _ (T : Set (MvPolynomial (Fin N) k)) := hT.symm
    _ ≤ Ideal.span W := Submodule.span_le.2 hApproximation

theorem aeval_smul_of_is_homogeneous10 {A : Type} [CommRing A] [Algebra k A]
    {G : MvPolynomial (Fin N) k} {e : ℕ} (hG : G.IsHomogeneous e) (c : A) (y : Fin N → A) :
    aeval (c • y) G = c ^ e * aeval y G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := hG.degree_eq_sum_deg_support hd
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  rw [hdeg, Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  ring

theorem ker_aeval_dehomogenized {K : Type} [Field K] [Algebra k K] (x : Fin N → K) (b : Fin N)
    (hb : x b ≠ 0) :
    RingHom.ker (aeval (R := k) fun i => x i / x b) =
      Ideal.span (insert (X b - 1) (homogeneousRelations2 (k := k) x)) := by
  classical
  set z : Fin N → K := fun i => x i / x b
  have hxz : x b • z = x := by
    funext i
    simp [z, mul_div_cancel₀ _ hb]
  have hEvalEq6 : ∀ {G : MvPolynomial (Fin N) k} {e : ℕ}, G.IsHomogeneous e →
      aeval x G = x b ^ e * aeval z G := fun {G e} hG => by
    have := aeval_smul_of_is_homogeneous10 hG (x b) z
    rwa [hxz] at this
  ext F
  rw [RingHom.mem_ker]
  constructor
  · intro hF
    set D := F.totalDegree
    set homogenized : MvPolynomial (Fin N) k :=
      ∑ e ∈ Finset.range (D + 1), X b ^ (D - e) * homogeneousComponent e F with hCard
    have hsum : ∑ e ∈ Finset.range (D + 1), homogeneousComponent e F = F :=
      sum_homogeneousComponent F
    have hHomogeneous6 : homogenized.IsHomogeneous D := by
      refine IsHomogeneous.sum _ _ D fun e he => ?_
      have := (isHomogeneous_X_pow (R := k) b (D - e)).mul (homogeneousComponent_isHomogeneous e F)
      rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 he))] at this
    have hHomEvalZero : aeval x homogenized = 0 := by
      have : aeval x homogenized = x b ^ D * aeval z F := by
        rw [hCard, map_sum]
        conv_rhs => rw [← hsum]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [map_mul, map_pow, aeval_X, hEvalEq6 (homogeneousComponent_isHomogeneous e F),
          ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 he))]
      rw [this, hF, mul_zero]
    have hdiff : homogenized - F ∈ Ideal.span {X b - 1} := by
      have : homogenized - F =
          ∑ e ∈ Finset.range (D + 1), (X b ^ (D - e) - 1) * homogeneousComponent e F := by
        conv_lhs => rw [← hsum]
        rw [hCard, ← Finset.sum_sub_distrib]
        simp only [sub_mul, one_mul]
      rw [this]
      exact Ideal.sum_mem _ fun e _ => Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.2 (sub_one_dvd_pow_sub_one _ _))
    have hHomMem : homogenized ∈ Ideal.span (insert (X b - 1) (homogeneousRelations2 (k := k) x)) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨⟨D, hHomogeneous6⟩, hHomEvalZero⟩)
    have hHomSubMem : homogenized - F ∈ Ideal.span (insert (X b - 1) (homogeneousRelations2 (k := k) x)) :=
      Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hdiff
    simpa using Ideal.sub_mem _ hHomMem hHomSubMem
  · intro hF
    have hle : Ideal.span (insert (X b - 1) (homogeneousRelations2 (k := k) x)) ≤
        RingHom.ker (aeval (R := k) z) := by
      refine Ideal.span_le.2 fun G hG => ?_
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hG with rfl | ⟨⟨e, hG⟩, hx0⟩
      · simp [z, div_self hb]
      · rw [hEvalEq6 hG] at hx0
        exact (mul_eq_zero.1 hx0).resolve_left (pow_ne_zero _ hb)
    exact (RingHom.mem_ker).1 (hle hF)

theorem exists_multiplier_clearing_dehomogenization {κ : Type} {f : κ → MvPolynomial (Fin N) k}
    (hf : ∀ a, ∃ e, (f a).IsHomogeneous e) {g h : MvPolynomial (Fin N) k}
    (hg : ∃ e, g.IsHomogeneous e)
    {F : Type} [Field F] [Algebra k F] {y : Fin N → F} {b : Fin N} (hb : y b ≠ 0)
    (hh : aeval ((y b)⁻¹ • y) h ≠ 0) (hmem : h * g ∈ Ideal.span (insert (X b - 1) (Set.range f))) :
    ∃ H, aeval y H ≠ 0 ∧ H * g ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨eg, hg4⟩ := hg
  let P := MvPolynomial (Fin N) k
  let L := Localization.Away (X b : P)
  let ι : L := IsLocalization.Away.invSelf (S := L) (X b : P)
  have hι : algebraMap P L (X b) * ι = 1 := IsLocalization.Away.mul_invSelf (X b : P)
  let ψ : P →ₐ[k] L := aeval (ι • fun i => algebraMap P L (X i))
  have hinj : Function.Injective (algebraMap P L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero b))
  have halg : ∀ p : P, aeval (fun i => algebraMap P L (X i)) p = algebraMap P L p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C, IsScalarTower.algebraMap_apply k P L]; rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  have hPsiHomogeneous : ∀ {p : P} {e : ℕ}, p.IsHomogeneous e → ψ p = ι ^ e * algebraMap P L p :=
    fun {p e} hp => by rw [← halg]; exact aeval_smul_of_is_homogeneous10 hp _ _
  have hPsiX2 : ∀ i, ψ (X i) = ι * algebraMap P L (X i) := fun i => aeval_X _ _
  have hPsiX : ψ (X b - 1) = 0 := by
    rw [map_sub, map_one, hPsiX2, mul_comm, hι, sub_self]
  set J : Ideal P := Ideal.span (Set.range f)
  have hPsiIdeal : J ≤ (J.map (algebraMap P L)).comap ψ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨e, he⟩ := hf a
    rw [SetLike.mem_coe, Ideal.mem_comap, hPsiHomogeneous he]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨a, rfl⟩))
  rw [Ideal.span_insert, Submodule.mem_sup] at hmem
  obtain ⟨u, hu, w, hw, huw⟩ := hmem
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  have h1 : ψ h * (ι ^ eg * algebraMap P L g) ∈ J.map (algebraMap P L) := by
    rw [← hPsiHomogeneous hg4, ← map_mul, ← huw, map_add, map_mul, hPsiX, mul_zero, zero_add]
    exact hPsiIdeal hw
  obtain ⟨⟨⟨w', hw'⟩, s⟩, hs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (X b : P)) L).1 h1
  obtain ⟨n, hn⟩ := s.2
  obtain ⟨m, H0, hHNonneg⟩ := IsLocalization.Away.surj (X b : P) (ψ h)
  simp only at hs
  rw [← hn, map_pow] at hs
  refine ⟨H0 * X b ^ n, ?_, ?_⟩
  ·
    have hu : IsUnit ((aeval y : P →ₐ[k] F).toRingHom (X b)) := by
      simpa using hb
    let ev : L →+* F := IsLocalization.Away.lift (X b : P) hu
    have hRealization : ∀ p : P, ev (algebraMap P L p) = aeval y p := fun p =>
      IsLocalization.Away.lift_eq (X b : P) hu p
    have hEvIota : ev ι = (y b)⁻¹ := by
      have := congrArg ev hι
      rw [map_mul, map_one, hRealization, aeval_X] at this
      exact eq_inv_of_mul_eq_one_right this
    have hEvCompPsi : ev.comp ψ.toRingHom = (aeval ((y b)⁻¹ • y) : P →ₐ[k] F).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · change ev (ψ (C r)) = aeval ((y b)⁻¹ • y) (C r)
        rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply k P L, hRealization, (aeval y).commutes]
      · change ev (ψ (X i)) = aeval ((y b)⁻¹ • y) (X i)
        rw [hPsiX2, map_mul, hEvIota, hRealization, aeval_X, aeval_X]
        rfl
    have hEvalHom : aeval y H0 = aeval ((y b)⁻¹ • y) h * y b ^ m := by
      rw [← hRealization, ← hHNonneg, map_mul, map_pow, hRealization, aeval_X]
      congr 1
      exact RingHom.congr_fun hEvCompPsi h
    rw [map_mul, map_pow, aeval_X, hEvalHom]
    exact mul_ne_zero (mul_ne_zero hh (pow_ne_zero _ hb)) (pow_ne_zero _ hb)
  · have heq : H0 * X b ^ n * g = w' * X b ^ (m + eg) := by
      apply hinj
      have hMapEquiv : algebraMap P L (X b) ^ eg * ι ^ eg = 1 := by rw [← mul_pow, hι, one_pow]
      simp only [map_mul, map_pow, pow_add]
      rw [← hHNonneg, ← hs]
      linear_combination
        -(ψ h * algebraMap P L (X b) ^ m * algebraMap P L (X b) ^ n * algebraMap P L g) * hMapEquiv
    rw [heq]
    exact J.mul_mem_right _ hw'

end ArithmeticCore.Hyperbolic2.JacobianRankCriterion
