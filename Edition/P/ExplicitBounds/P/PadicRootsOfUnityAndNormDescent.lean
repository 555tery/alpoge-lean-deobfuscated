/- Reading edition
Studies prime-to-p roots of unity in the p-adic algebraic closure, showing they have norm
one and are mutually far apart, and uses this to show adjoined elements have norms
realized by base field elements.
-/

import Mathlib.Tactic
import P.ExplicitBounds.A.AffineChartsAndArithmeticPoints
import P.ExplicitBounds.A.AbelianVarietyPointsAndUniformization
import P.ExplicitBounds.P.PlacesFromPadicEmbeddings

namespace ArithBounds.Embedding6

open NumberField
section
variable {F : AlgebraicIntermediateField} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem antitone_of_le {m m' : ℕ} {g : RingAut RationalAlgebraicClosure} (h : IsInertiaAboveBound m' g)
    (hm : m ≤ m') :
    IsInertiaAboveBound m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : AlgebraicIntermediateField}

theorem exists_finset_fixed_implies_mem_fixing_group (M : AlgebraicIntermediateField) [NumberField M] :
    ∃ S : Finset RationalAlgebraicClosure, ∀ g : RingAut RationalAlgebraicClosure, (∀ a ∈ S, g a = a) → g ∈ absoluteFixingGroup M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : RationalAlgebraicClosure), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : RationalAlgebraicClosure) * (b i : RationalAlgebraicClosure) := by
    have := congrArg (algebraMap M RationalAlgebraicClosure) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6.IndexSet

open NumberField Module IntermediateField Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def primeToPRootsOfUnity2 (p : ℕ) [Fact p.Prime] : Set (PadicAlgCl p) := {ζ | ∃ N, ¬ p ∣ N ∧ ζ ^ N = 1}

theorem norm_eq_one_of_prime_to_p_root {ζ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) :
    ‖ζ‖ = 1 := by
  have h0 : N ≠ 0 := by rintro rfl; simp at hN
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])

theorem one_le_norm_sub_of_distinct_roots2 {ζ ξ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1)
    (h' : ξ ^ N = 1)
    (hNonzero : ζ ≠ ξ) : 1 ≤ ‖ζ - ξ‖ := by
  by_contra h1
  have h2 := norm_eq_one_of_prime_to_p_root hN h'
  have h0 : ξ ≠ 0 := by rintro rfl; simp at h2
  have h3 : (ζ / ξ) ^ N = 1 := by rw [div_pow, h, h', div_one]
  have h4 : ‖ζ / ξ - 1‖ < 1 := by rwa [div_sub_one h0, norm_div, h2, div_one, ← not_le]
  have h5 : ζ / ξ - 1 ≠ 0 := fun h => hNonzero ((div_eq_one_iff_eq h0).1 (sub_eq_zero.1 h))
  generalize ζ / ξ = η at *
  have h6 : ∀ i : ℕ, ‖η ^ i - 1‖ < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) by ring]
      exact norm_add_lt (by rwa [norm_mul, norm_eq_one_of_prime_to_p_root hN h3, one_mul]) h4
  have h7 : ∑ i ∈ Finset.range N, η ^ i = 0 := by
    have := geom_sum_mul η N
    rw [h3, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right h5
  have hBound104 := norm_sum_lt (Finset.range N) one_pos fun i _ => h6 i
  rw [Finset.sum_sub_distrib, h7] at hBound104
  exact hN (torsionInput.norm_natCast_lt_one_iff_dvd.1 (by simpa using hBound104))

theorem exists_root_close_of_pow_near_one {x : PadicAlgCl p} {N : ℕ} (hN : N ≠ 0)
    (h : ‖x ^ N - 1‖ < 1) :
    ∃ ζ, ζ ^ N = 1 ∧ ‖x - ζ‖ < 1 := by
  by_contra h1
  have hm : (X ^ N - C 1 : (PadicAlgCl p)[X]).Monic := monic_X_pow_sub_C 1 hN
  have h2 := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hm x
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h2
  rw [h2] at h
  refine absurd h (not_lt.2 (Multiset.prod_induction (fun y : PadicAlgCl p => 1 ≤ ‖y‖) _
    (fun a b ha hb => ?_) (by simp) fun a ha => ?_))
  · rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le ha hb
  · obtain ⟨ζ, h3, rfl⟩ := Multiset.mem_map.1 ha
    have h4 := (mem_roots hm.ne_zero).1 h3
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h4
    exact not_lt.1 fun h5 => h1 ⟨ζ, h4, h5⟩

theorem norm_mem_adjoin_roots_eq_norm_base (E : IntermediateField ℚ_[p] (PadicAlgCl p))
    {x : PadicAlgCl p}
    (hx : x ∈ adjoin E (primeToPRootsOfUnity2 p)) : ∃ a : E, ‖x‖ = ‖(a : PadicAlgCl p)‖ := by
  obtain ⟨T, hT, hx⟩ := exists_finset_of_mem_adjoin hx
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : FiniteDimensional E (adjoin E (T : Set (PadicAlgCl p))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  generalize hL : adjoin E (T : Set (PadicAlgCl p)) = L at *
  have hAlgHomExt := algHom_ext_of_eq_adjoin E (K := PadicAlgCl p) hL.symm
  have hsub : (T : Set (PadicAlgCl p)) ⊆ L := hL ▸ subset_adjoin E _
  have iso : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : L), ‖σ y‖ = ‖(y : PadicAlgCl p)‖ := by
    intro σ y
    have h1 := minpoly.algHom_eq (σ.restrictScalars ℚ_[p]) σ.injective y
    have h2 := minpoly.algHom_eq (L.val.restrictScalars ℚ_[p]) L.val.injective y
    exact congrArg spectralValue (h1.trans h2.symm)
  let M : Submonoid L :=
    { carrier := {y | ∃ N, ¬ p ∣ N ∧ y ^ N = 1}
      one_mem' := ⟨1, hp.out.not_dvd_one, one_pow _⟩
      mul_mem' := by
        rintro a b ⟨N, h1, h2⟩ ⟨N', h3, h4⟩
        refine ⟨N * N', fun h => (hp.out.dvd_mul.1 h).elim h1 h3, ?_⟩
        rw [mul_pow, pow_mul, h2, mul_comm N, pow_mul, h4, one_pow, one_pow, one_mul] }
  have hM : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : M), ‖σ y‖ = 1 := by
    rintro σ ⟨y, N, h1, h2⟩
    exact norm_eq_one_of_prime_to_p_root h1 (by rw [← map_pow, h2, map_one])
  by_contra h
  have := char_coeff_norm_lt (fun σ : L →ₐ[E] PadicAlgCl p =>
    (σ : L →* PadicAlgCl p).comp M.subtype)
    le_rfl (fun σ y => (hM σ y).le) (fun σ τ hNonzero => ?_) _ Finset.univ (fun σ => σ ⟨x, hx⟩) ‖x‖ rfl
    (fun y => ?_) L.val (Finset.mem_univ _)
  · simp at this
  · by_contra h1
    refine hNonzero (hAlgHomExt fun t ht => ?_)
    obtain ⟨N, h2, h3⟩ := hT ht
    have h4 : (⟨t, hsub ht⟩ : L) ^ N = 1 := Subtype.ext h3
    by_contra h5
    refine h1 ⟨⟨⟨t, hsub ht⟩, N, h2, h4⟩, ?_⟩
    rw [one_mul]
    have h6 : ∀ σ : L →ₐ[E] PadicAlgCl p, σ ⟨t, hsub ht⟩ ^ N = 1 := fun σ =>
      (map_pow σ _ N).symm.trans ((congrArg σ h4).trans (map_one σ))
    exact one_le_norm_sub_of_distinct_roots2 h2 (h6 σ) (h6 τ) h5
  · change ‖∑ σ : L →ₐ[E] PadicAlgCl p, σ ⟨x, hx⟩ * σ y‖ < _
    refine lt_of_le_of_ne (norm_sum_le3 _ (norm_nonneg _) fun σ _ => ?_) fun h1 => h ?_
    · rw [norm_mul, hM, mul_one, iso]
    · refine ⟨Algebra.trace E L (⟨x, hx⟩ * y), ?_⟩
      rw [← h1]
      congr 1
      simp only [← map_mul]
      exact (trace_eq_sum_embeddings (PadicAlgCl p)).symm

theorem exists_norm_eq_of_mem_adjoin_range {k : Type} [Field k] [CharZero k] (ι : k →+* PadicAlgCl p)
    {a : PadicAlgCl p}
    (ha : a ∈ adjoin ℚ_[p] (Set.range ι)) : ∃ w, ‖a‖ = ‖ι w‖ := by
  have h1 : ∀ q : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) q ∈ ι.fieldRange.topologicalClosure := by
    intro q
    refine (Padic.denseRange_ratCast p).induction_on q
      (isClosed_closure.preimage (continuous_algebraMap _ _)) fun r => ?_
    exact ι.fieldRange.le_topologicalClosure ⟨r, by simp⟩
  have h2 : a ∈ closure (Set.range ι) :=
    (adjoin_le_iff (T := ι.fieldRange.topologicalClosure.toIntermediateField h1)).2
      ι.fieldRange.le_topologicalClosure ha
  rcases eq_or_ne a 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 h2 _ (norm_pos_iff.2 h0)
  exact ⟨w, (norm_eq_of_sub_lt (by rwa [dist_eq_norm] at hw)).symm⟩

theorem inertia_fixed_norm_descent : InertiaFixedNormDescent2 := by
  intro k _ p hp e z hz
  have : IsAlgClosure ℚ RationalAlgebraicClosure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ RationalAlgebraicClosure := IsAlgClosure.isGalois ℚ RationalAlgebraicClosure
  let ι : k →+* PadicAlgCl p := e.comp (algebraMap k RationalAlgebraicClosure)
  let E := adjoin ℚ_[p] (Set.range ι)
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : IsAlgClosure E (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have : IsGalois E (PadicAlgCl p) := IsAlgClosure.isGalois _ _
  suffices h : e z ∈ adjoin E (primeToPRootsOfUnity2 p) by
    obtain ⟨a, ha⟩ := norm_mem_adjoin_roots_eq_norm_base E h
    obtain ⟨w, hw⟩ := exists_norm_eq_of_mem_adjoin_range ι a.2
    exact ⟨w, ha.trans hw⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin E (primeToPRootsOfUnity2 p)),
    mem_fixedField_iff]
  intro γ hγ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hγ
  have iso : ∀ x, ‖γ x‖ = ‖x‖ := fun x =>
    (spectralNorm_eq_of_equiv (γ.restrictScalars ℚ_[p]) x).symm
  let _ : Algebra RationalAlgebraicClosure (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ RationalAlgebraicClosure (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : RationalAlgebraicClosure →ₐ[ℚ] PadicAlgCl p := ((γ : PadicAlgCl p →+* PadicAlgCl p).comp e).toRatAlgHom
  have h3 : ∀ x, e (φ.restrictNormal' RationalAlgebraicClosure x) = γ (e x) :=
    fun x => φ.restrictNormal_commutes RationalAlgebraicClosure x
  let g : absoluteFixingGroup k := ⟨(φ.restrictNormal' RationalAlgebraicClosure).toRingEquiv, fun w hw => e.injective
    ((h3 w).trans (γ.commutes ⟨e w, subset_adjoin _ _ ⟨⟨w, hw⟩, rfl⟩⟩))⟩
  have h4 : ∀ x, e (g.1 x) = γ (e x) := h3
  rw [← h4, hz g fun x hx => ?_]
  rw [pow_one, map_sub, h4]
  rcases hx.eq_or_lt with h5 | h5
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have : NumberField ℚ⟮x⟯ := ⟨⟩
    obtain ⟨N, h6, h7, -, hBound104⟩ :=
      exists_exponent_pow_near_one (e.comp (algebraMap ℚ⟮x⟯ RationalAlgebraicClosure))
    obtain ⟨ζ, hGrowth, hAux2⟩ :=
      exists_root_close_of_pow_near_one h6 (hBound104 ⟨x, mem_adjoin_simple_self ℚ x⟩ h5)
    replace hAux2 : ‖e x - ζ‖ < 1 := hAux2
    have hEleven := norm_sub_lt ((iso _).trans_lt hAux2) hAux2
    rwa [map_sub, hγ ζ (subset_adjoin _ _ ⟨N, h7, hGrowth⟩), sub_sub_sub_cancel_right] at hEleven
  · exact norm_sub_lt ((iso _).trans_lt h5) h5

end ArithBounds.Embedding6.IndexSet

namespace ArithBounds.Embedding6

open MvPolynomial
variable {J : Type} [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)]

theorem exists_defined_generators_of_galois_vanishing {σ : Type} (k : AlgebraicIntermediateField)
    (f : MvPolynomial σ RationalAlgebraicClosure) :
    ∃ T : Finset (MvPolynomial σ RationalAlgebraicClosure), (∀ m ∈ T, ∀ d, m.coeff d ∈ k) ∧
      f ∈ Ideal.span (T : Set (MvPolynomial σ RationalAlgebraicClosure)) ∧
      ∀ x : σ → RationalAlgebraicClosure, (∀ g : absoluteFixingGroup k, eval (fun i => g.1 (x i)) f = 0) → ∀ m ∈ T,
        eval x m = 0 := by
  classical
  obtain ⟨b, h1, -, h2, h3⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty (FixedPoints.subfield (absoluteFixingGroup k) RationalAlgebraicClosure) id)
      (Set.empty_subset (f.coeffs : Set RationalAlgebraicClosure))
  lift b to Finset RationalAlgebraicClosure using f.coeffs.finite_toSet.subset h1
  have h4 : ∀ d, ∃ c : RationalAlgebraicClosure → FixedPoints.subfield (absoluteFixingGroup k) RationalAlgebraicClosure, ∑ a ∈ b,
    c a • a = f.coeff d :=
    fun d => by
      by_cases h : f.coeff d = 0
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (h2 (coeff_mem_coeffs d h))
        exact ⟨c, hc⟩
  choose c hc using h4
  let F : RationalAlgebraicClosure → MvPolynomial σ RationalAlgebraicClosure :=
    fun a => ∑ d ∈ f.support, monomial d (c d a : RationalAlgebraicClosure)
  have h5 : f = ∑ a ∈ b, C a * F a := by
    simp only [F, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d _ => ?_)
    rw [← map_sum, ← hc]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  refine ⟨b.image F, ?_, h5 ▸ Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _
    (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem F ha))), fun x hx => ?_⟩
  · simp only [Finset.forall_mem_image, F, coeff_sum, coeff_monomial]
    refine fun a _ d => sum_mem fun d' _ => ?_
    split_ifs
    · exact mem_of_fixed_by_absolute_fixing_group k (c d' a).2
    · exact zero_mem _
  · rw [Finset.forall_mem_image]
    refine linearIndepOn_finset_iff.1 (FixedPoints.linearIndependent_smul_of_linearIndependent
      (absoluteFixingGroup k) RationalAlgebraicClosure h3) (fun a => eval x (F a)) (funext fun g => ?_)
    have h6 := congrArg g.1 (hx g⁻¹)
    rw [h5, map_zero, map_sum, map_sum] at h6
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h6
    have h7 : ∀ d, g.1 (c d a) = c d a := fun d => (c d a).2 g
    have hBound104 : ∀ y, g.1 (g⁻¹.1 y) = y := fun y => g.1.apply_symm_apply y
    simp only [F, map_mul, eval_C, map_sum, eval_monomial, Finsupp.prod, map_prod, map_pow, h7, hBound104]
    exact mul_comm _ _

end ArithBounds.Embedding6
