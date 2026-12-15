/- Reading edition
Shows that adjoining roots of unity of order prime to p preserves norm values and derives
norm descent for algebraic numbers satisfying a Galois fixedness condition.
-/

import P.AdditionalResults.I.InertiaFixedNormDescent
import P.AdditionalResults.P.PadicCharacterAndEmbeddingSeparation

namespace AbelianVarietyArithmetic.ArithmeticAuxiliaries

open NumberField Module IntermediateField Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def primeToPRootsOfUnity (p : ℕ) [Fact p.Prime] : Set (PadicAlgCl p) := {ζ | ∃ N, ¬ p ∣ N ∧ ζ ^ N = 1}

theorem norm_eq_one_of_pow_eq_one2 {ζ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) : ‖ζ‖ = 1 := by
  have h0 : N ≠ 0 := by rintro rfl; simp at hN
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])

theorem one_le_norm_sub_of_distinct_roots {ζ ξ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) (h' : ξ ^ N = 1)
    (hNonzero : ζ ≠ ξ) : 1 ≤ ‖ζ - ξ‖ := by
  by_contra h1
  have h2 := norm_eq_one_of_pow_eq_one2 hN h'
  have h0 : ξ ≠ 0 := by rintro rfl; simp at h2
  have h3 : (ζ / ξ) ^ N = 1 := by rw [div_pow, h, h', div_one]
  have h4 : ‖ζ / ξ - 1‖ < 1 := by rwa [div_sub_one h0, norm_div, h2, div_one, ← not_le]
  have h5 : ζ / ξ - 1 ≠ 0 := fun h => hNonzero ((div_eq_one_iff_eq h0).1 (sub_eq_zero.1 h))
  generalize ζ / ξ = η at *
  have hPowNear : ∀ i : ℕ, ‖η ^ i - 1‖ < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) by ring]
      exact norm_add_lt_of_lt (by rwa [norm_mul, norm_eq_one_of_pow_eq_one2 hN h3, one_mul]) h4
  have h7 : ∑ i ∈ Finset.range N, η ^ i = 0 := by
    have := geom_sum_mul η N
    rw [h3, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right h5
  have hNormOne10 := norm_sum_lt_of_forall_lt (Finset.range N) one_pos fun i _ => hPowNear i
  rw [Finset.sum_sub_distrib, h7] at hNormOne10
  exact hN (norm_nat_cast_lt_one_iff_dvd.1 (by simpa using hNormOne10))

theorem exists_nearby_root_of_unity {x : PadicAlgCl p} {N : ℕ} (hN : N ≠ 0) (h : ‖x ^ N - 1‖ < 1) :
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

theorem norm_mem_base_of_adjoin_tame_roots (E : IntermediateField ℚ_[p] (PadicAlgCl p)) {x : PadicAlgCl p}
    (hx : x ∈ adjoin E (primeToPRootsOfUnity p)) : ∃ a : E, ‖x‖ = ‖(a : PadicAlgCl p)‖ := by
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
    exact norm_eq_one_of_pow_eq_one2 h1 (by rw [← map_pow, h2, map_one])
  by_contra h
  have := character_coeff_lt_of_sum_lt (fun σ : L →ₐ[E] PadicAlgCl p => (σ : L →* PadicAlgCl p).comp M.subtype)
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
    have hPowNear : ∀ σ : L →ₐ[E] PadicAlgCl p, σ ⟨t, hsub ht⟩ ^ N = 1 := fun σ =>
      (map_pow σ _ N).symm.trans ((congrArg σ h4).trans (map_one σ))
    exact one_le_norm_sub_of_distinct_roots h2 (hPowNear σ) (hPowNear τ) h5
  · change ‖∑ σ : L →ₐ[E] PadicAlgCl p, σ ⟨x, hx⟩ * σ y‖ < _
    refine lt_of_le_of_ne (val_sum_le_log_card _ (norm_nonneg _) fun σ _ => ?_) fun h1 => h ?_
    · rw [norm_mul, hM, mul_one, iso]
    · refine ⟨Algebra.trace E L (⟨x, hx⟩ * y), ?_⟩
      rw [← h1]
      congr 1
      simp only [← map_mul]
      exact (trace_eq_sum_embeddings (PadicAlgCl p)).symm

theorem norm_mem_image_of_adjoin_padic {k : Type} [Field k] [CharZero k] (ι : k →+* PadicAlgCl p) {a : PadicAlgCl p}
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
  exact ⟨w, (norm_eq_of_norm_sub_lt (by rwa [dist_eq_norm] at hw)).symm⟩

theorem norm_descent_of_galois_fixed : InertiaFixedNormDescent := by
  intro k _ p hp e z hz
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  let ι : k →+* PadicAlgCl p := e.comp (algebraMap k AlgNumbers)
  let E := adjoin ℚ_[p] (Set.range ι)
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : IsAlgClosure E (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have : IsGalois E (PadicAlgCl p) := IsAlgClosure.isGalois _ _
  suffices h : e z ∈ adjoin E (primeToPRootsOfUnity p) by
    obtain ⟨a, ha⟩ := norm_mem_base_of_adjoin_tame_roots E h
    obtain ⟨w, hw⟩ := norm_mem_image_of_adjoin_padic ι a.2
    exact ⟨w, ha.trans hw⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin E (primeToPRootsOfUnity p)), mem_fixedField_iff]
  intro γ hγ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hγ
  have iso : ∀ x, ‖γ x‖ = ‖x‖ := fun x =>
    (spectralNorm_eq_of_equiv (γ.restrictScalars ℚ_[p]) x).symm
  let _ : Algebra AlgNumbers (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : AlgNumbers →ₐ[ℚ] PadicAlgCl p := ((γ : PadicAlgCl p →+* PadicAlgCl p).comp e).toRatAlgHom
  have h3 : ∀ x, e (φ.restrictNormal' AlgNumbers x) = γ (e x) := fun x => φ.restrictNormal_commutes AlgNumbers x
  let g : absoluteGaloisGroup k := ⟨(φ.restrictNormal' AlgNumbers).toRingEquiv, fun w hw => e.injective
    ((h3 w).trans (γ.commutes ⟨e w, subset_adjoin _ _ ⟨⟨w, hw⟩, rfl⟩⟩))⟩
  have h4 : ∀ x, e (g.1 x) = γ (e x) := h3
  rw [← h4, hz g fun x hx => ?_]
  rw [pow_one, map_sub, h4]
  rcases hx.eq_or_lt with h5 | h5
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have : NumberField ℚ⟮x⟯ := ⟨⟩
    obtain ⟨N, hPowNear, h7, -, hNormOne10⟩ := exists_common_unit_residue_exponent (e.comp (algebraMap ℚ⟮x⟯ AlgNumbers))
    obtain ⟨ζ, hZetaSpec, hAux⟩ := exists_nearby_root_of_unity hPowNear (hNormOne10 ⟨x, mem_adjoin_simple_self ℚ x⟩ h5)
    replace hAux : ‖e x - ζ‖ < 1 := hAux
    have hContra := norm_sub_lt_of_lt ((iso _).trans_lt hAux) hAux
    rwa [map_sub, hγ ζ (subset_adjoin _ _ ⟨N, h7, hZetaSpec⟩), sub_sub_sub_cancel_right] at hContra
  · exact norm_sub_lt_of_lt ((iso _).trans_lt h5) h5

end AbelianVarietyArithmetic.ArithmeticAuxiliaries
