/- Reading edition
Embeds individual Witt relation families into a product family, controls their weighted
relation spaces, and shows that the defining relations commute with coefficient maps.
-/

import P.Arithmetic.I.IntegralModelsAndGoodReductionBounds
import P.Arithmetic.E.EmbeddingProductNonvanishing

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding (mapCoordIndex wittMap_rename_genericWitt rename_mem_weightedSubmodule indexWeight_mapDomain_reindex)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open D (depthTwo productDepth embedAtIndex mem_weight_at_most_mono4 weight_at_most_mono13 prod_mem_weight_at_most6 mem_weight_at_most_scale prod_weight_bound_and_mem_sup4 ev_comp_eq_ev_comp_rename rename_mem_weight_at_least3
  map_embed_comp_map_const ev_embed_at_index embed_at_index_mem_weight_at_most embed_at_index_frobenius_lift)

namespace ProductWittRelations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ} {R : Type} [CommRing R]

def relationWittFamily2 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    CoordinateFamily p (Fin 2) (CoordPolynomial K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (wittVariables p depthTwo K) (MvPolynomial.map (σ i) (ρ q))

def productRelationFamily (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) :
    CoordinateFamily p (Fin 2 × Fin d) (CoordPolynomial K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => wittVariables p (productDepth d) K (l, q.2)) (ρ q.1)

theorem map_embed_relation_witt_family (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    CoordinateFamily.map (embedAtIndex K i : CoordPolynomial K depthTwo →+* CoordPolynomial K (productDepth d)) (relationWittFamily2 σ ρ i) = fun j => productRelationFamily σ ρ (j, i) := by
  funext j
  simp only [CoordinateFamily.map, relationWittFamily2, productRelationFamily]
  rw [eval₂_comp_left, eval₂_map, map_embed_comp_map_const]
  congr 1
  funext l
  exact wittMap_rename_genericWitt (φ := fun l : Fin 5 => (l, i)) (depPrime := depthTwo) (dep := productDepth d) (fun _ => rfl) l

theorem relation_space_map_embed_le (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (relationSpace p K 2 k (relationWittFamily2 σ ρ i)).map (embedAtIndex K i).toLinearMap ≤ relationSpace p K 2 k' (productRelationFamily σ ρ) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (mapCoordIndex (fun j : Fin 2 => (j, i)) (depPrime := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_mem_weight_at_least3 (ω := 1) _ _ hA'.1, rename_mem_weightedSubmodule (ω := 1) _ (mem_weight_at_most_mono4 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_map_eq, map_embed_relation_witt_family]
  exact (DFunLike.congr_fun (ev_comp_eq_ev_comp_rename (depPrime := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (productRelationFamily σ ρ)) A).symm

theorem embed_at_index_mem_ideal_weight (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R)
    (n k hCompat8 : ℕ) (hk : hCompat8 ≤ k) (i : Fin d) {P : CoordPolynomial K depthTwo}
    (hP : P ∈ (Submodule.span K {wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1)} ⊔ relationSpace p K 2 hCompat8 (relationWittFamily2 σ ρ i)) *
      weightAtMost p depthTwo K 1 hCompat8) :
    embedAtIndex K i P ∈ Submodule.span K {wittFrobeniusSubstitution p (productDepth d) K (X (0, i)) ^ (n + 1)} * weightAtMost p (productDepth d) K 1 hCompat8 ⊔
      relationSpace p K 2 k (productRelationFamily σ ρ) * weightAtMost p (productDepth d) K 1 hCompat8 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1)} ⊔ relationSpace p K 2 hCompat8 (relationWittFamily2 σ ρ i) ≤
      (Submodule.span K {wittFrobeniusSubstitution p (productDepth d) K (X (0, i)) ^ (n + 1)} ⊔ relationSpace p K 2 k (productRelationFamily σ ρ)).comap
        (embedAtIndex K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, embed_at_index_frobenius_lift]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (relation_space_map_embed_le σ ρ i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1)} ⊔ relationSpace p K 2 hCompat8 (relationWittFamily2 σ ρ i)) *
      weightAtMost p depthTwo K 1 hCompat8 ≤ ((Submodule.span K {wittFrobeniusSubstitution p (productDepth d) K (X (0, i)) ^ (n + 1)} ⊔
        relationSpace p K 2 k (productRelationFamily σ ρ)) * weightAtMost p (productDepth d) K 1 hCompat8).comap (embedAtIndex K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v hWitness => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (embed_at_index_mem_weight_at_most (ω := 1) i hWitness)
  exact h2 hP

end ProductWittRelations
open ProductWittRelations

theorem exists_null_witt_polynomial_of_local_bounds {d k p n c : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (z : Fin 5 → R) (ω : Fin 5 → ℝ)
    {epsilon6 : ℝ} (hτ : 0 ≤ epsilon6) (hkLe4 : n + 1 ≤ c) (hk : 2 * d * c ≤ k)
    (hP : ∀ i, ∃ P : CoordPolynomial (PrimeFieldClosure p) depthTwo, P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 c ∧ P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) ω n ∧
      P ∈ (Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p depthTwo (PrimeFieldClosure p) (X 0) ^ (n + 1)} ⊔ relationSpace p (PrimeFieldClosure p) 2 c (relationWittFamily2 σ ρ i)) *
        weightAtMost p depthTwo (PrimeFieldClosure p) 1 c ∧
      ev (PrimeFieldClosure p) depthTwo (fun l => σ i (z l)) P ≠ 0) :
    ∃ TaggedIndex ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (PrimeFieldClosure p) 2 k (productRelationFamily σ ρ)
        (fun q => epsilon6 * ω q.1) (fun _ => d * n * epsilon6) (fun _ _ => (∏ i, wittFrobeniusSubstitution p _ _ (X ((0 : Fin 5), i))) ^ (n + 1)) 1,
      ev (PrimeFieldClosure p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) TaggedIndex ≠ 0 := by
  classical
  choose P hP1 hP2 hPProp3 hPNeZero3 using hP
  have hdMulLe : (d : ℝ) * c ≤ k := by
    have : d * c ≤ k := (Nat.mul_le_mul_right c (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have hdMulDoubleLe : (d : ℝ) * (2 * c) ≤ k := by
    have : d * (2 * c) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, embedAtIndex (PrimeFieldClosure p) i (P i), ?_, ?_⟩
  · have hProdMem : ∏ i, embedAtIndex (PrimeFieldClosure p) i (P i) ∈ weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 k := by
      refine mem_weight_at_most_mono4 (prod_mem_weight_at_most6 _ _ (fun _ => (c : ℝ)) fun i _ => embed_at_index_mem_weight_at_most (ω := 1) i (hP1 i)) ?_
      simpa using hdMulLe
    have hwt : ∏ i, embedAtIndex (PrimeFieldClosure p) i (P i) ∈
        weightAtMost p (productDepth d) (PrimeFieldClosure p) (fun q => epsilon6 * ω q.1) (d * n * epsilon6) := by
      refine mem_weight_at_most_mono4 (prod_mem_weight_at_most6 _ _ (fun _ => epsilon6 * (n : ℝ)) fun i _ =>
        embed_at_index_mem_weight_at_most (ω := fun q => epsilon6 * ω q.1) i (mem_weight_at_most_scale hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have hMainBound : ∏ i, embedAtIndex (PrimeFieldClosure p) i (P i) ∈
        (Submodule.span (PrimeFieldClosure p) {(∏ i : Fin d, wittFrobeniusSubstitution p (productDepth d) (PrimeFieldClosure p) (X (0, i))) ^ (n + 1)} ⊔
          relationSpace p (PrimeFieldClosure p) 2 k (productRelationFamily σ ρ)) * weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p (productDepth d) (PrimeFieldClosure p) (X (0, i)) ^ (n + 1)} ≤
          weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 ((n + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : wittFrobeniusSubstitution p (productDepth d) (PrimeFieldClosure p) (X (0, i)) ∈ weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 ((1 : ℕ) : ℝ) :=
          SevenSlotEmbedding.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using pow_mem_weight_le hx (n + 1)
      have hy := fun i : Fin d => embed_at_index_mem_ideal_weight σ ρ n k c
        ((Nat.le_mul_of_pos_left c (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (hPProp3 i)
      have hc : ∀ i : Fin d, embedAtIndex (PrimeFieldClosure p) i (P i) ∈ weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 (c : ℝ) :=
        fun i => embed_at_index_mem_weight_at_most (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have hBetaLe : ((n + 1 : ℕ) : ℝ) + c ≤ 2 * c := by
        have : ((n + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hkLe4
        linarith
      have key := (prod_weight_bound_and_mem_sup4 _ _ _ hBetaLe (by linarith : (c : ℝ) ≤ 2 * c)
        (by linarith : (c : ℝ) ≤ 2 * c) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hWitness => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (weight_at_most_mono13 hdMulLe hWitness))
        (Submodule.mul_le.2 fun u hu v hWitness => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (weight_at_most_mono13 hdMulDoubleLe hWitness))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hProdMem, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => hMainBound⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [ev_embed_at_index]; exact hPNeZero3 i


theorem rho_map_compatibility : rhoMapCompatibility := by
  intro a N R S _ _ φ G m0 q
  have key : weightedHomogenize a N (G.map (Polynomial.mapRingHom φ)) = MvPolynomial.map φ (weightedHomogenize a N G) := by
    unfold weightedHomogenize
    rw [Polynomial.sum_eq_of_subset (p := G.map (Polynomial.mapRingHom φ)) _ (fun _ => by simp)
      (Polynomial.support_map_subset _ _), Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.sum_eq_of_subset (p := (G.coeff i).map φ) _ (fun _ => by simp) (Polynomial.support_map_subset _ _),
      Polynomial.sum_def, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  fin_cases q
  · simp only [rho2, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [key, map_rename]
  · simp [rho2]

end ArithmeticCore.EffectiveDiophantineBounds
