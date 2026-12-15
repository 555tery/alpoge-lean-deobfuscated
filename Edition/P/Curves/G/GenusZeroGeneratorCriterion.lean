/- Reading edition
Shows that a transcendental generator of a function field forces genus zero and an
integral closure equal to the polynomial subalgebra, using valuation and Laurent order
computations.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace genus_zero_generator_criterion_holds
open Polynomial IntermediateField Module
open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem adjoin_simple_inv_eq4 (u : K) : k⟮u⁻¹⟯ = k⟮u⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k u)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k u⁻¹)

theorem aeval_mem_valuation_subring13 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (hWitness : v ∈ Q) (p : k[X]) : aeval v p ∈ Q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hQ c) (pow_mem hWitness n)

theorem valuation_algebra_map_eq_one10 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {c : k}
    (hc : c ≠ 0) : Q.valuation (algebraMap k K c) = 1 := by
  have h1 := (Q.valuation_le_one_iff _).2 (hQ c⁻¹)
  have h0 : Q.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h1
  exact le_antisymm ((Q.valuation_le_one_iff _).2 (hQ c)) ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1)

theorem valuation_aeval_eq_one_of_coeff_zero_ne_zero2 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (hWitness : Q.valuation v < 1) (q : k[X]) (hq : q.coeff 0 ≠ 0) : Q.valuation (aeval v q) = 1 := by
  have hQEval2 : v ∈ Q := (Q.valuation_le_one_iff _).1 hWitness.le
  conv_lhs => rw [← divX_mul_X_add q]
  rw [map_add, map_mul, aeval_X, aeval_C, Valuation.map_add_eq_of_lt_right, valuation_algebra_map_eq_one10 Q hQ hq]
  rw [valuation_algebra_map_eq_one10 Q hQ hq, map_mul]
  calc _ ≤ 1 * Q.valuation v := by
        rw [one_mul]
        exact mul_le_of_le_one_left' ((Q.valuation_le_one_iff _).2 (aeval_mem_valuation_subring13 Q hQ hQEval2 _))
    _ < 1 := by rw [one_mul]; exact hWitness

theorem mem_subsystem_iff (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (hNz2 : v ≠ 0) (hWitness : Q.valuation v < 1) (a b : ℕ) (r s : k[X]) (hr : r.coeff 0 ≠ 0)
    (hs : s.coeff 0 ≠ 0) : v ^ a * aeval v r / (v ^ b * aeval v s) ∈ Q ↔ b ≤ a := by
  rw [← Q.valuation_le_one_iff, map_div₀, map_mul, map_mul, map_pow, map_pow,
    valuation_aeval_eq_one_of_coeff_zero_ne_zero2 Q hQ hWitness r hr, valuation_aeval_eq_one_of_coeff_zero_ne_zero2 Q hQ hWitness s hs, mul_one, mul_one]
  have h0 : 0 < Q.valuation v := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hNz2)
  rw [div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 hWitness]

theorem exists_X_pow_mul_coeff_zero_ne (p : k[X]) (hp : p ≠ 0) :
    ∃ (a : ℕ) (q : k[X]), p = (Polynomial.X : k[X]) ^ a * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  exact ⟨_, q, by simpa using h, fun h0 => hn (by simpa using X_dvd_iff.2 h0)⟩

theorem mem_of_common_generator_valuation_lt_one {v : K} (hK : k⟮v⟯ = ⊤) (Q P : ValuationSubring K)
    (hQ : ∀ a : k, algebraMap k K a ∈ Q) (hP : ∀ a : k, algebraMap k K a ∈ P) (hNz2 : v ≠ 0)
    (hQEval2 : Q.valuation v < 1) (symplecticPoly : P.valuation v < 1) (y : K) (hy : y ∈ Q) : y ∈ P := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k y).1 (by rw [hK]; exact mem_top)
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨a, r', rfl, hr'⟩ := exists_X_pow_mul_coeff_zero_ne r hr
  obtain ⟨b, s', rfl, hs'⟩ := exists_X_pow_mul_coeff_zero_ne s hs
  simp only [map_mul, map_pow, aeval_X] at hy ⊢
  exact (mem_subsystem_iff P hP hNz2 symplecticPoly a b r' s' hr' hs').2 ((mem_subsystem_iff Q hQ hNz2 hQEval2 a b r' s' hr' hs').1 hy)


theorem valuation_inv_lt_one_of_not_mem4 (Q : ValuationSubring K) {u : K} (hu : u ∉ Q) : Q.valuation u⁻¹ < 1 := by
  have h1 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  refine lt_of_le_of_ne ((Q.valuation_le_one_iff _).2 h1) fun h => hu ?_
  rw [← Q.valuation_le_one_iff, ← inv_inv u, map_inv₀, h, inv_one]

theorem order_map_algebra_map_eq_zero2 (j : K →ₐ[k] k⸨X⸩) (c : k) : (j (algebraMap k K c)).order = 0 := by
  rw [j.commutes, LaurentSeries.algebraMap_apply]; exact HahnSeries.order_C

theorem order_inv3 (j : K →ₐ[k] k⸨X⸩) {y : K} (hy : y ≠ 0) : (j y⁻¹).order = -(j y).order := by
  have h1 : j y ≠ 0 := (map_ne_zero j).2 hy
  have h2 : j y⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hy)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hy, map_one, HahnSeries.order_one] at this
  omega

theorem regular_away_of_negative_order_generator (hPIn : RationalPlacesAndLaurentEmbeddings) (j : K →ₐ[k] k⸨X⸩) {u : K} (hu : k⟮u⟯ = ⊤)
    (ho : (j u).order < 0) : MilnorWood2.Field.IsRegularAwayFromCenter j u := by
  obtain ⟨HasIntegralGrading, -, hjAux2⟩ := (hPIn k K).2 j
  have hConstantsMem2 : ∀ a : k, algebraMap k K a ∈ HasIntegralGrading := fun a => (hjAux2 _).1 (by rw [order_map_algebra_map_eq_zero2])
  have hu0 : u ≠ 0 := by rintro rfl; simp at ho
  have huNotMem : u ∉ HasIntegralGrading := fun h => absurd ((hjAux2 u).2 h) (not_le.2 ho)
  rintro P hP ⟨y, hyAux2, hy⟩
  by_contra hu'
  have := mem_of_common_generator_valuation_lt_one (by rw [adjoin_simple_inv_eq4]; exact hu) P HasIntegralGrading hP hConstantsMem2 (inv_ne_zero hu0)
    (valuation_inv_lt_one_of_not_mem4 P hu') (valuation_inv_lt_one_of_not_mem4 HasIntegralGrading huNotMem) y hyAux2
  exact absurd ((hjAux2 y).2 this) (not_le.2 hy)

theorem closure_eq_adjoin_of_generator {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    integralClosureAdjoin k u = Algebra.adjoin k {u} := by
  let R := Algebra.adjoin k {u}
  let e : k[X] ≃ₐ[k] R := (AlgEquiv.ofInjective (aeval u) (transcendental_iff_injective.1 ht)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k u).symm)
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff k z).1 (by rw [hu]; exact mem_top)
    exact ⟨⟨_, aeval_mem_adjoin_singleton k u⟩, ⟨_, aeval_mem_adjoin_singleton k u⟩, h⟩
  have hb := IsIntegrallyClosed.integralClosure_eq_bot R K
  ext x
  change x ∈ integralClosure R K ↔ x ∈ R
  rw [hb, Algebra.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem transcendental_inv {u : K} (ht : Transcendental k u) : Transcendental k u⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.1 h)

theorem inv_pow_mul_aeval_mem_sup {u : K} (hu0 : u ≠ 0) (n : ℕ) (p : k[X]) :
    u⁻¹ ^ n * aeval u p ∈
      (Algebra.adjoin k {u}).toSubmodule ⊔ (Algebra.adjoin k {u⁻¹}).toSubmodule := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
  | monomial i c =>
    rw [aeval_monomial]
    rcases le_total n i with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_left
      have : u⁻¹ ^ n * (algebraMap k K c * u ^ (n + m)) = algebraMap k K c * u ^ m := by
        rw [pow_add, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u) m)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_right
      have : u⁻¹ ^ (i + m) * (algebraMap k K c * u ^ i) = algebraMap k K c * u⁻¹ ^ m := by
        rw [pow_add, inv_pow, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u⁻¹) m)

theorem isFunctionField_of_generator {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    IsFunctionField2 k K := by
  refine ⟨⟨u, ht, Module.finite_of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.2 hu]; omega)⟩,
    fun x hx => ?_⟩
  have hi : IsIntegral (Algebra.adjoin k {u}) x := hx.isIntegral.tower_top
  have hx' : x ∈ Algebra.adjoin k {u} := by
    rw [← closure_eq_adjoin_of_generator ht hu]; exact hi
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  by_cases hp : p.natDegree = 0
  · exact ⟨p.coeff 0, by rw [eq_C_of_natDegree_eq_zero hp]; simp⟩
  · have hp0 : p ≠ 0 := fun h => hp (by simp [h])
    exact absurd (IsAlgebraic.of_aeval p hp
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 hp0)) hx) ht

theorem genus_zero_of_transcendental_generator [PerfectField k] (hB : CurveArithmeticPrerequisites) {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    MilnorWood2.HasRiemannRochGenus k K 0 := by
  have hF := isFunctionField_of_generator ht hu
  have hu0 : u ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hCoverData2 := hB.hGeneratorData2 k K hF.1 u ht
  obtain ⟨-, hH⟩ := (hB.hArithmeticData2 k K).2 hF
  obtain ⟨-, hr⟩ := hH _ _ hCoverData2.1
  refine ((hB.hArithmeticData2 k K).1 0).2 ⟨hF, ?_⟩
  rw [← hr]
  have : Subsingleton (H (integralClosureAdjoin k u) (integralClosureAdjoin k u⁻¹)) := by
    apply Submodule.Quotient.subsingleton_iff.2
    apply Submodule.comap_subtype_eq_top.2
    intro x hx
    obtain ⟨n, hn⟩ := (hCoverData2.2.2.1 x).1 hx
    rw [closure_eq_adjoin_of_generator ht hu, Algebra.adjoin_singleton_eq_range_aeval] at hn
    obtain ⟨p, hp⟩ := hn
    have hx' : x = u⁻¹ ^ n * aeval u p := by
      have hp' : aeval u p = u ^ n * x := hp
      rw [hp', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
    rw [hx', closure_eq_adjoin_of_generator ht hu, closure_eq_adjoin_of_generator (transcendental_inv ht) (by rw [adjoin_simple_inv_eq4]; exact hu)]
    exact inv_pow_mul_aeval_mem_sup hu0 n p
  exact Module.finrank_zero_of_subsingleton

theorem exists_generator_order_neg_of_genus_zero [PerfectField k] (hB : CurveArithmeticPrerequisites) (hSumHeight : PoleOrderDegreeAndClosure) (j : K →ₐ[k] k⸨X⸩)
    (hg : MilnorWood2.HasRiemannRochGenus k K 0) (ht : ∃ t, (j t).order = 1) :
    ∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0 := by
  have hGapLe := Set.encard_eq_zero.1 (hB.order_nonpos_and_gap_encard_eq k K 0 j hg ht).1.2
  have h1 : (1 : ℕ) ∉ {m : ℕ | ∀ f ∈ regularOff2 j, f.order ≠ -(m : ℤ)} := by
    rw [hGapLe]; simp
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at h1
  obtain ⟨f, hf, hfo⟩ := h1
  obtain ⟨y, hy, rfl⟩ := ((hB.place_properties k K 0 j hg ht).1 f).1 hf
  have hyo : (j y).order = -((1 : ℕ) : ℤ) := by simpa using hfo
  obtain ⟨-, hd, -⟩ := hSumHeight k K 0 j hg ht y 1 hy hyo one_pos
  exact ⟨y, finrank_eq_one_iff_eq_top.1 hd, by rw [hyo]; norm_num⟩

end genus_zero_generator_criterion_holds

theorem genus_zero_generator_criterion_holds : GenusZeroOfPoleOrderFormula := by
  intro hB hSumHeight k K _ _ _ _
  refine ⟨fun u ht hu => ⟨genus_zero_generator_criterion_holds.genus_zero_of_transcendental_generator hB ht hu, genus_zero_generator_criterion_holds.closure_eq_adjoin_of_generator ht hu⟩, ?_⟩
  intro j hg ht
  refine ⟨genus_zero_generator_criterion_holds.exists_generator_order_neg_of_genus_zero hB hSumHeight j hg ht, fun u hu ho => ?_⟩
  have hoff := genus_zero_generator_criterion_holds.regular_away_of_negative_order_generator hB.hDegreeBound18 j hu ho
  refine ⟨hoff, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j u).order = -(n : ℤ) := ⟨(-(j u).order).toNat, by omega⟩
  obtain ⟨-, hd, -⟩ := hSumHeight k K 0 j hg ht u n hoff hn (by omega)
  rw [IntermediateField.finrank_eq_one_iff_eq_top.2 hu] at hd
  omega

end ArithmeticCore.SmoothCurveData
