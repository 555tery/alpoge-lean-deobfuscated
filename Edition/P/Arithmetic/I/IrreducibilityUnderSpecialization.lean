/- Reading edition
Encodes bounded monic factorizations by polynomial equations and excludes their solutions
after specialization over subrings containing a fixed finite set of elements.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open Polynomial
open scoped Polynomial.Bivariate

variable {k : Type} [Field k] [IsAlgClosed k]

theorem exists_finite_no_common_zero_data {σ ι : Type} [Finite σ] (p : ι → MvPolynomial σ k)
    (hp : ∀ x : σ → k, ∃ i, MvPolynomial.eval x (p i) ≠ 0) :
    ∃ T : Finset k, ∀ (V : Subring k), (∀ a ∈ T, a ∈ V) → ∀ q : ι → MvPolynomial σ V,
      (∀ i, MvPolynomial.map V.subtype (q i) = p i) → ∀ (hFirstCoord2 : Type) [Field hFirstCoord2] (r : V →+* hFirstCoord2) (x : σ → hFirstCoord2),
        ∃ i, MvPolynomial.eval₂ r x (q i) ≠ 0 := by
  classical
  have h1 : (1 : MvPolynomial σ k) ∈ Ideal.span (Set.range p) := by
    have hWitness : (1 : MvPolynomial σ k) ∈
        MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k (Ideal.span (Set.range p))) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      obtain ⟨i, hi⟩ := hp x
      have hz := hx (p i) (Ideal.subset_span ⟨i, rfl⟩)
      exact absurd hz hi
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hWitness
    obtain ⟨m, hm⟩ := hWitness
    simpa using hm
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.support.biUnion fun i => (c i).coeffs, fun V hT q hq hFirstCoord2 _ r x => ?_⟩
  have hlift : ∀ i, ∃ h : MvPolynomial σ V, MvPolynomial.map V.subtype h = c i := by
    intro i
    by_cases hi : i ∈ c.support
    · have hsub : ((c i).coeffs : Set k) ⊆ Set.range V.subtype := by
        intro a ha
        exact ⟨⟨a, hT a (Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)⟩, rfl⟩
      exact MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
    · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hi]⟩
  choose h hh using hlift
  have hsum : ∑ i ∈ c.support, h i * q i = 1 := by
    apply MvPolynomial.map_injective _ V.subtype_injective
    simp only [map_sum, map_mul, hh, hq, map_one]
    simpa [Finsupp.sum] using hc
  by_contra hNonzero
  push Not at hNonzero
  have := congrArg (MvPolynomial.eval₂Hom r x) hsum
  simp [map_sum, hNonzero] at this

private def monicBivariateTemplate {R : Type} [CommRing R] (m N : ℕ) (c : Fin m × Fin (N + 1) → R) : R[X][Y] :=
  X ^ m + ∑ j : Fin m, C (∑ i : Fin (N + 1), C (c (j, i)) * X ^ (i : ℕ)) * X ^ (j : ℕ)

private theorem map_monic_bivariate_template {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m N : ℕ)
    (c : Fin m × Fin (N + 1) → R) : (monicBivariateTemplate m N c).map (mapRingHom f) = monicBivariateTemplate m N (f ∘ c) := by
  simp [monicBivariateTemplate, Polynomial.map_sum]

private theorem nat_degree_monic_bivariate_template {R : Type} [CommRing R] [Nontrivial R] (m N : ℕ)
    (c : Fin m × Fin (N + 1) → R) : (monicBivariateTemplate m N c).natDegree = m := by
  rw [monicBivariateTemplate, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt _

private theorem eq_monic_bivariate_template {R : Type} [CommRing R] {f : R[X][Y]} (hf : f.Monic) {N : ℕ}
    (hN : ∀ j, (f.coeff j).natDegree ≤ N) :
    f = monicBivariateTemplate f.natDegree N (fun t => (f.coeff t.1).coeff t.2) := by
  conv_lhs => rw [hf.as_sum]
  rw [monicBivariateTemplate, ← Fin.sum_univ_eq_sum_range (fun j => C (f.coeff j) * X ^ j)]
  refine congrArg (X ^ f.natDegree + ·) (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (fun a => C a * X ^ (j : ℕ)) ?_
  exact (as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (hN j))).trans
    (Fin.sum_univ_eq_sum_range (fun i => C ((f.coeff j).coeff i) * X ^ i) (N + 1)).symm

private theorem coeff_coeff_swap3 {R : Type} [CommRing R] (p : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases hm : m = i <;> by_cases hn : n = j <;> simp [hm, hn, coeff_monomial]

private theorem coeff_degree_le_of_mul_eq {R : Type} [CommRing R] [IsDomain R] {f g H : R[X][Y]}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f * g = H) {N : ℕ} (hH : ∀ j, (H.coeff j).natDegree ≤ N) (j : ℕ) :
    (f.coeff j).natDegree ≤ N := by
  have hNonzero : ∀ p : R[X][Y], p ≠ 0 → Bivariate.swap p ≠ 0 := fun p hp h0 =>
    hp (by simpa [Bivariate.swap_swap_apply] using congrArg Bivariate.swap h0)
  have hHs : (Bivariate.swap H).natDegree ≤ N := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    ext j
    rw [coeff_coeff_swap3, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hH j) hi)
  rw [← hfg, map_mul, natDegree_mul (hNonzero f hf) (hNonzero g hg)] at hHs
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [← coeff_coeff_swap3, coeff_eq_zero_of_natDegree_lt (show (Bivariate.swap f).natDegree < i by omega)]
  simp

private def factorizationDifference {R : Type} [CommRing R] (n1 hFirstBound4 N : ℕ) (G : R[X][Y]) :
    (MvPolynomial ((Fin n1 × Fin (N + 1)) ⊕ (Fin hFirstBound4 × Fin (N + 1))) R)[X][Y] :=
  monicBivariateTemplate n1 N (fun t => MvPolynomial.X (Sum.inl t)) * monicBivariateTemplate hFirstBound4 N (fun t => MvPolynomial.X (Sum.inr t)) -
    G.map (mapRingHom MvPolynomial.C)

private theorem map_factorization_difference {R S : Type} [CommRing R] [CommRing S] (n1 hFirstBound4 N : ℕ) (G : R[X][Y])
    (φ : MvPolynomial ((Fin n1 × Fin (N + 1)) ⊕ (Fin hFirstBound4 × Fin (N + 1))) R →+* S) :
    (factorizationDifference n1 hFirstBound4 N G).map (mapRingHom φ) =
      monicBivariateTemplate n1 N (fun t => φ (MvPolynomial.X (Sum.inl t))) *
        monicBivariateTemplate hFirstBound4 N (fun t => φ (MvPolynomial.X (Sum.inr t))) - G.map (mapRingHom (φ.comp MvPolynomial.C)) := by
  simp only [factorizationDifference, Polynomial.map_sub, Polynomial.map_mul, map_monic_bivariate_template, Polynomial.map_map,
    mapRingHom_comp]
  rfl

private theorem coeff_coeff_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (P : A[X][Y]) (j i : ℕ) :
    ((P.map (mapRingHom φ)).coeff j).coeff i = φ ((P.coeff j).coeff i) := by
  simp [coeff_map]

private theorem exists_finite_factor_exclusion_data (n1 hFirstBound4 N : ℕ) (h1 : 0 < n1) {G : k[X][Y]} (hG : Irreducible G) :
    ∃ T : Finset k, ∀ V : Subring k, (∀ a ∈ T, a ∈ V) → ∀ G' : V[X][Y], G'.map (mapRingHom V.subtype) = G →
      ∀ (hFirstCoord2 : Type) [Field hFirstCoord2] (r : V →+* hFirstCoord2) (c1 : Fin n1 × Fin (N + 1) → hFirstCoord2) (c2 : Fin hFirstBound4 × Fin (N + 1) → hFirstCoord2),
        0 < hFirstBound4 → monicBivariateTemplate n1 N c1 * monicBivariateTemplate hFirstBound4 N c2 ≠ G'.map (mapRingHom r) := by
  classical
  by_cases h2 : 0 < hFirstBound4
  swap
  · exact ⟨∅, fun _ _ _ _ _ _ _ _ _ h => absurd h h2⟩
  have hp : ∀ x, ∃ termIndex : ℕ × ℕ, MvPolynomial.eval x (((factorizationDifference n1 hFirstBound4 N G).coeff termIndex.1).coeff termIndex.2) ≠ 0 := by
    intro x
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    have hm := map_factorization_difference n1 hFirstBound4 N G (MvPolynomial.eval x)
    have h0 : (factorizationDifference n1 hFirstBound4 N G).map (mapRingHom (MvPolynomial.eval x)) = 0 := by
      ext j i
      rw [coeff_coeff_map]
      simpa using imported_bound_spec (j, i)
    have hc : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id k := by
      ext a
      simp
    rw [h0, hc, mapRingHom_id, Polynomial.map_id, eq_comm, sub_eq_zero] at hm
    rcases hG.isUnit_or_isUnit hm.symm with hu | hu
    · have := natDegree_eq_zero_of_isUnit hu
      rw [nat_degree_monic_bivariate_template] at this
      omega
    · have := natDegree_eq_zero_of_isUnit hu
      rw [nat_degree_monic_bivariate_template] at this
      omega
  obtain ⟨T, hT⟩ := exists_finite_no_common_zero_data _ hp
  refine ⟨T, fun V hV G' hG' hFirstCoord2 _ r c1 c2 _ heq => ?_⟩
  have hq : ∀ termIndex : ℕ × ℕ, MvPolynomial.map V.subtype (((factorizationDifference n1 hFirstBound4 N G').coeff termIndex.1).coeff termIndex.2) =
      ((factorizationDifference n1 hFirstBound4 N G).coeff termIndex.1).coeff termIndex.2 := by
    intro termIndex
    have hm := map_factorization_difference n1 hFirstBound4 N G' (MvPolynomial.map V.subtype)
    have hC : G'.map (mapRingHom ((MvPolynomial.map (σ := Fin n1 × Fin (N + 1) ⊕ Fin hFirstBound4 × Fin (N + 1))
        V.subtype).comp MvPolynomial.C)) = G.map (mapRingHom MvPolynomial.C) := by
      rw [MvPolynomial.map_comp_C, ← hG', Polynomial.map_map, mapRingHom_comp]
    simp only [MvPolynomial.map_X] at hm
    rw [hC] at hm
    have := congrArg (fun P => (P.coeff termIndex.1).coeff termIndex.2) hm
    rw [coeff_coeff_map] at this
    exact this
  obtain ⟨termIndex, hji⟩ := hT V hV _ hq hFirstCoord2 r (Sum.elim c1 c2)
  apply hji
  have hZeroTerm := map_factorization_difference n1 hFirstBound4 N G' (MvPolynomial.eval₂Hom r (Sum.elim c1 c2))
  simp only [MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, MvPolynomial.eval₂Hom_comp_C] at hZeroTerm
  rw [heq, sub_self] at hZeroTerm
  have := congrArg (fun P => (P.coeff termIndex.1).coeff termIndex.2) hZeroTerm
  simpa [coeff_coeff_map] using this

theorem exists_finite_irreducibility_data {G : k[X][Y]} (hm : G.Monic) (hG : Irreducible G) :
    ∃ T : Finset k, ∀ (V : Subring k), (∀ a ∈ T, a ∈ V) → ∀ G' : V[X][Y],
      G'.map (mapRingHom V.subtype) = G → ∀ (hFirstCoord2 : Type) [Field hFirstCoord2] (r : V →+* hFirstCoord2),
        Irreducible (G'.map (mapRingHom r)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, G.natDegree = n := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, ∀ j, (G.coeff j).natDegree ≤ N := by
    refine ⟨G.support.sup fun j => (G.coeff j).natDegree, fun j => ?_⟩
    by_cases hj : j ∈ G.support
    · exact Finset.le_sup (f := fun j => (G.coeff j).natDegree) hj
    · rw [notMem_support_iff.mp hj, natDegree_zero]
      exact Nat.zero_le _
  have key : ∀ n1 : ℕ, ∃ T : Finset k, 0 < n1 → ∀ V : Subring k, (∀ a ∈ T, a ∈ V) → ∀ G' : V[X][Y],
      G'.map (mapRingHom V.subtype) = G → ∀ (hFirstCoord2 : Type) [Field hFirstCoord2] (r : V →+* hFirstCoord2)
        (c1 : Fin n1 × Fin (N + 1) → hFirstCoord2) (c2 : Fin (n - n1) × Fin (N + 1) → hFirstCoord2),
        0 < n - n1 → monicBivariateTemplate n1 N c1 * monicBivariateTemplate (n - n1) N c2 ≠ G'.map (mapRingHom r) := by
    intro n1
    by_cases h1 : 0 < n1
    · obtain ⟨T, hT⟩ := exists_finite_factor_exclusion_data n1 (n - n1) N h1 hG
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose T hT using key
  refine ⟨(Finset.range n).biUnion T, fun V hV G' hG' hFirstCoord2 _ r => ?_⟩
  have hinj : Function.Injective (mapRingHom V.subtype) := Polynomial.map_injective _ V.subtype_injective
  have hGPrimeMonic : G'.Monic := by
    have h := hm.leadingCoeff
    rw [← hG', leadingCoeff_map_of_injective hinj] at h
    exact hinj (h.trans (map_one _).symm)
  have hdeg : G'.natDegree = n := by
    rw [← hn, ← hG', natDegree_map_eq_of_injective hinj]
  have hcoeff : ∀ j, ((G'.map (mapRingHom r)).coeff j).natDegree ≤ N := by
    intro j
    rw [coeff_map, coe_mapRingHom]
    refine natDegree_map_le.trans ?_
    have := hN j
    rw [← hG', coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective V.subtype_injective] at this
    exact this
  have hHarmonic2 : (G'.map (mapRingHom r)).Monic := hGPrimeMonic.map _
  have hHDegree : (G'.map (mapRingHom r)).natDegree = n := by rw [hGPrimeMonic.natDegree_map, hdeg]
  have hnNonneg : n ≠ 0 := by
    intro h0
    have h1 : G = 1 := (Polynomial.Monic.natDegree_eq_zero hm).mp (hn.trans h0)
    exact not_irreducible_one (h1 ▸ hG)
  rw [hHarmonic2.irreducible_iff_natDegree]
  refine ⟨fun h1 => hnNonneg (by rw [← hHDegree, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  by_contra hNonzero
  push Not at hNonzero
  have hfd : f.natDegree + g.natDegree = n := by rw [← hHDegree, ← hfg, hf.natDegree_mul hg]
  have hfN := coeff_degree_le_of_mul_eq hf.ne_zero hg.ne_zero hfg hcoeff
  have hgEq2 := coeff_degree_le_of_mul_eq hg.ne_zero hf.ne_zero ((mul_comm g f).trans hfg) hcoeff
  have hgDegree : g.natDegree = n - f.natDegree := by omega
  have hT' := hT f.natDegree (Nat.pos_of_ne_zero hNonzero.1) V
    (fun a ha => hV a (Finset.mem_biUnion.mpr ⟨f.natDegree, Finset.mem_range.mpr (by omega), ha⟩)) G' hG' hFirstCoord2 r
    (fun t => (f.coeff t.1).coeff t.2)
  rw [← hgDegree] at hT'
  exact hT' (fun t => (g.coeff t.1).coeff t.2) (Nat.pos_of_ne_zero hNonzero.2)
    (by rw [← eq_monic_bivariate_template hf hfN, ← eq_monic_bivariate_template hg hgEq2, hfg])

end ArithmeticCore.FrobeniusProjectiveFiltration
