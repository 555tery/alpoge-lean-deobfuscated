/- Reading edition
Uses differentiation modulo an ideal and matrix minors to select derivations giving a unit
Jacobian on a cotangent-independent family in a local ring.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements

public section

noncomputable section

namespace ArithmeticCore.Complete2.SelectUnitJacobianSubframe

open IsLocalRing Matrix

theorem deriv_sum_mul_sub_sum_mul_deriv_mem {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (d : Derivation ℤ R R)
    (a q : ι → R) (hq : ∀ k, q k ∈ I) : d (∑ k, a k * q k) - ∑ k, a k * d (q k) ∈ I := by
  have h : d (∑ k, a k * q k) - ∑ k, a k * d (q k) = ∑ k, q k * d (a k) := by
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hq k)

theorem mem_ideal_of_vec_mul_mem {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (I : Ideal R) (D : Matrix ι ι R)
    (hD : IsUnit D.det) (b : ι → R) (hb : ∀ j, (b ᵥ* D) j ∈ I) (k : ι) : b k ∈ I := by
  have h : b = (b ᵥ* D) ᵥ* D⁻¹ := by rw [vecMul_vecMul, mul_nonsing_inv D hD, vecMul_one]
  rw [h]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hb j)

theorem exists_submatrix_det_ne_zero3 {K : Type} [Field K] {r n : ℕ} (M : Matrix (Fin r) (Fin n) K)
    (hM : LinearIndependent K M.row) : ∃ l : Fin r ↪ Fin n, (M.submatrix id l).det ≠ 0 := by
  have hrank : M.rank = r := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hM, Fintype.card_fin]
  obtain ⟨κ, a, ha, hSpanEq, hli⟩ := exists_linearIndependent' K M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hli, hSpanEq, ← rank_eq_finrank_span_cols, hrank]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have hcols : LinearIndependent K (M.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

end ArithmeticCore.Complete2.SelectUnitJacobianSubframe

namespace ArithmeticCore.Complete2

open IsLocalRing Matrix SelectUnitJacobianSubframe

theorem select_unit_jacobian_subframe : SelectUnitJacobianSubframe := by
  intro R _ _ n r δ p z hp hDeriv hz
  have hpMaxIdeal : ∀ k, p k ∈ maximalIdeal R := fun k => hp ▸ Ideal.subset_span (Set.mem_range_self k)
  have hza : ∀ i, ∃ a : Fin n → R, ∑ k, a k * p k = z i := fun i =>
    Ideal.mem_span_range_iff_exists_fun.1 (hp ▸ hz.1 i)
  choose a ha using hza
  let Z : Matrix (Fin r) (Fin n) (ResidueField R) := (Matrix.of fun i j => δ j (z i)).map (residue R)
  have hrows : LinearIndependent (ResidueField R) Z.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    choose c hc using fun i => residue_surjective (g i)
    let b : Fin n → R := fun k => ∑ i, c i * a i k
    have hsum : ∑ i, c i * z i = ∑ k, b k * p k := by
      simp only [b, ← ha, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    have hSumDeltaMem : ∀ j, ∑ i, c i * δ j (z i) ∈ maximalIdeal R := by
      intro j
      rw [← residue_eq_zero_iff]
      have := congrFun hg j
      simpa [Z, hc] using this
    have hVecMulMem : ∀ j, (b ᵥ* Matrix.of fun k j => δ j (p k)) j ∈ maximalIdeal R := by
      intro j
      have h1 := deriv_sum_mul_sub_sum_mul_deriv_mem _ (δ j) c z hz.1
      have h2 := deriv_sum_mul_sub_sum_mul_deriv_mem _ (δ j) b p hpMaxIdeal
      have h3 : (b ᵥ* Matrix.of fun k j => δ j (p k)) j = ∑ i, c i * δ j (z i)
          + (δ j (∑ i, c i * z i) - ∑ i, c i * δ j (z i)) - (δ j (∑ k, b k * p k) - ∑ k, b k * δ j (p k)) := by
        rw [hsum]
        simp only [vecMul, dotProduct, of_apply]
        abel
      rw [h3]
      exact Ideal.sub_mem _ (Ideal.add_mem _ (hSumDeltaMem j) h1) h2
    have hb : ∀ k, b k ∈ maximalIdeal R := mem_ideal_of_vec_mul_mem _ _ hDeriv b hVecMulMem
    have hSumSqMem : ∑ i, c i * z i ∈ maximalIdeal R ^ 2 := by
      rw [hsum, pow_two]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hb k) (hpMaxIdeal k)
    intro i
    rw [← hc i]
    exact (residue_eq_zero_iff _).2 (hz.2 c hSumSqMem i)
  obtain ⟨l, hl⟩ := exists_submatrix_det_ne_zero3 Z hrows
  refine ⟨l, ?_⟩
  rw [← residue_ne_zero_iff_isUnit, jacobianDet4, RingHom.map_det]
  convert hl using 2
  ext i m
  simp [Z]

end ArithmeticCore.Complete2
