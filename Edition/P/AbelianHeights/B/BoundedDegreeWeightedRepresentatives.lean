/- Reading edition
Shows every weighted homogeneous polynomial is congruent modulo a cone ideal to one of the
same weight with total degree bounded by weight plus a constant, by reducing zero-weight
variables modulo monic relations.
-/

module
public import P.AbelianHeights.C.ConeAtlasAndWittRepresentationCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

private theorem weight_eq_zero_iff_support {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h hWitness => (h hWitness).resolve_left hWitness, fun h hWitness => .inr (h hWitness)⟩

private theorem weightedComponent_zero_eq_aeval {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent w 0 φ = aeval (fun v => if w v = 0 then X v else 0) φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s a rfl),
      aeval_monomial, algebraMap_eq]
    by_cases hs : Finsupp.weight w s = 0
    · simp only [hs, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v hWitness => ?_
      simp only [(weight_eq_zero_iff_support w s).mp hs v hWitness, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, hWitness, hwv⟩ := not_forall₂.mp (mt (weight_eq_zero_iff_support w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero hWitness (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp hWitness)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem exists_monic_of_zero_weight (𝒞 : Cone) (v : 𝒞.θ ⊕ 𝒞.η)
    (hWitness : 𝒞.lossWeight v = 0) : ∃ q : Polynomial ℤ, q.Monic ∧ q.eval₂ C (X v) ∈ 𝒞.I := by
  obtain t | y := v
  · simp [Cone.lossWeight] at hWitness
  obtain ⟨q, hq, hI⟩ := 𝒞.integral y
  refine ⟨q.map constantCoeff, hq.map _, ?_⟩
  have h := 𝒞.blockOfSubmodules _ hI 0
  rw [weightedComponent_zero_eq_aeval, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [show 𝒞.wt y = 0 by simpa [Cone.lossWeight] using hWitness]

section Reduction

variable {σ k : Type*} [CommRing k] (w : σ → ℕ) (q : σ → Polynomial ℤ)

private theorem monicEval_isWeightedHomogeneous_zero {v : σ} (hWitness : w v = 0) (r : Polynomial k) :
    (r.eval₂ C (X v) : MvPolynomial σ k).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  simpa [hWitness] using ((isWeightedHomogeneous_X k w v).pow i).C_mul (r.coeff i)

private theorem monicEval_totalDegree_le (v : σ) (r : Polynomial k) :
    (r.eval₂ C (X v) : MvPolynomial σ k).totalDegree ≤ r.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  rw [C_mul_X_pow_eq_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  simpa [Nat.lt_succ_iff] using hi

private def reducedMonomial2 (s : σ →₀ ℕ) : MvPolynomial σ k :=
  s.prod fun v e => if w v = 0 then
    ((Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else X v ^ e

private theorem reducedMonomial_isWeightedHomogeneous (s : σ →₀ ℕ) :
    (reducedMonomial2 (k := k) w q s).IsWeightedHomogeneous w (Finsupp.weight w s) := by
  rw [Finsupp.weight_apply, reducedMonomial2, Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  split_ifs with hWitness
  · simpa [hWitness] using monicEval_isWeightedHomogeneous_zero w hWitness _
  · exact (isWeightedHomogeneous_X k w v).pow _

private theorem reducedMonomial_totalDegree_le [Fintype σ] (hq : ∀ v, (q v).Monic)
    (s : σ →₀ ℕ) :
    (reducedMonomial2 (k := k) w q s).totalDegree ≤ Finsupp.weight w s + ∑ v, (q v).natDegree := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ s.support, (if w v = 0 then
          ((Polynomial.X ^ s v %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else
          X v ^ s v : MvPolynomial σ k).totalDegree
      ≤ ∑ v ∈ s.support, (s v * w v + (q v).natDegree) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with hWitness
        · refine le_add_left ((monicEval_totalDegree_le v _).trans ?_)
          exact (Polynomial.natDegree_modByMonic_le _ ((hq v).map _)).trans
            (Polynomial.natDegree_map_le)
        · refine le_add_right ?_
          rw [X_pow_eq_monomial]
          refine (totalDegree_monomial_le _ _).trans ?_
          simpa using Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hWitness)
    _ ≤ Finsupp.weight w s + ∑ v, (q v).natDegree := by
        rw [Finset.sum_add_distrib, Finsupp.weight_apply, Finsupp.sum]
        exact add_le_add (by simp) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

private theorem pow_sub_modByMonic_mem_map {I : Ideal (MvPolynomial σ ℤ)} {v : σ}
    (hI : (q v).eval₂ C (X v) ∈ I) (e : ℕ) :
    X v ^ e - (Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) ∈
      I.map (map (Int.castRingHom k)) := by
  have h := congrArg (Polynomial.eval₂ C (X v : MvPolynomial σ k))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ e) ((q v).map (Int.castRingHom k)))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  have hMapEq12 : ((q v).map (Int.castRingHom k)).eval₂ C (X v) =
      map (Int.castRingHom k) ((q v).eval₂ C (X v)) := by
    rw [Polynomial.hom_eval₂, map_X, map_comp_C, Polynomial.eval₂_map]
  rw [show X v ^ e - (Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) =
      ((q v).map (Int.castRingHom k)).eval₂ C (X v) *
        (Polynomial.X ^ e /ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) by
    rw [← h]; ring, hMapEq12]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hI)

private theorem monomial_sub_reducedMonomial_mem {I : Ideal (MvPolynomial σ ℤ)}
    (hI : ∀ v, w v = 0 → (q v).eval₂ C (X v) ∈ I) (s : σ →₀ ℕ) :
    monomial s 1 - reducedMonomial2 (k := k) w q s ∈ I.map (map (Int.castRingHom k)) := by
  rw [← Ideal.Quotient.eq, monomial_eq, C_1, one_mul, reducedMonomial2, Finsupp.prod,
    Finsupp.prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with hWitness
  · exact Ideal.Quotient.eq.mpr (pow_sub_modByMonic_mem_map q (hI v hWitness) _)
  · rfl

end Reduction

theorem weighted_rep_degree_bounded : BoundedHomogeneousRepresentatives2 := by
  classical
  intro 𝒞
  have key : ∀ v, ∃ q : Polynomial ℤ, q.Monic ∧ (𝒞.lossWeight v = 0 → q.eval₂ C (X v) ∈ 𝒞.I) := by
    intro v
    by_cases hWitness : 𝒞.lossWeight v = 0
    · obtain ⟨q, hq, hI⟩ := exists_monic_of_zero_weight 𝒞 v hWitness
      exact ⟨q, hq, fun _ => hI⟩
    · exact ⟨1, Polynomial.monic_one, fun h => absurd h hWitness⟩
  choose q hq hI using key
  refine ⟨∑ v, (q v).natDegree, fun k _ d G hG => ?_⟩
  have hw : ∀ s ∈ G.support, Finsupp.weight 𝒞.lossWeight s = d := fun s hs =>
    hG (mem_support_iff.mp hs)
  refine ⟨∑ s ∈ G.support, C (G.coeff s) * reducedMonomial2 𝒞.lossWeight q s, ?_, ?_, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
    exact hw s hs ▸ (reducedMonomial_isWeightedHomogeneous _ q s).C_mul _
  · refine totalDegree_finsetSum_le fun s hs => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, ← hw s hs]
    exact reducedMonomial_totalDegree_le _ q hq s
  · have h : G - ∑ s ∈ G.support, C (G.coeff s) * reducedMonomial2 𝒞.lossWeight q s =
        ∑ s ∈ G.support, C (G.coeff s) * (monomial s 1 - reducedMonomial2 𝒞.lossWeight q s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, C_mul_monomial, mul_one,
        support_sum_monomial_coeff]
    rw [h]
    exact Ideal.sum_mem _ fun s _ =>
      Ideal.mul_mem_left _ _ (monomial_sub_reducedMonomial_mem _ q hI s)

end ArithmeticCore.AbelianHeights2.SlotRelation
