/- Reading edition
Uses a nonzero augmented minor and coordinatewise rescaling to normalize tangent vectors
while controlling the determinant of the transformation.
-/

module
public import P.Arithmetic.T.TangentFormMinorSupportingStatements
public import P.Arithmetic.C.CramerBoundsForTangentFrames

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open Function Matrix AmpleCotangent2 AmpleCotangent2.TangentHeightLowerBound AmpleCotangent2.TangentHeightLowerBound.BoundedTangentNormalization

namespace ExistsRescaledBasisChange

variable {K : Type} [Field K] {κ : Type} {q : ℕ}

theorem exists_augmented_minor_ne_zero [Fintype κ] (z : κ → K) (y : Fin q → κ → K)
    (hli : LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K)) : ∃ I, augmentedMinor z y I ≠ 0 := by
  classical
  set M : Matrix (Fin (q + 1)) κ K := Matrix.of (Fin.cons z y : Fin (q + 1) → κ → K)
  have hrank : M.rank = q + 1 := by
    have hrows : LinearIndependent K M.row := hli
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrows, Fintype.card_fin]
  have htop : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨ι, a, -, hSpan, hind⟩ := exists_linearIndependent' K M.col
  rw [htop] at hSpan
  have : Finite ι := hind.finite
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = q + 1 := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hind hSpan.ge)
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin (q + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (augmentedMatrix4 z y (a ∘ e)).col := hind.comp e e.injective
  rw [← det_augmentedMatrix, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_cols_iff_isUnit.mp hcols

theorem augmented_minor_div_coords (z : κ → K) (y : Fin q → κ → K) (μ : κ → K) (I : Fin (q + 1) → κ) :
    augmentedMinor (fun l => z l / μ l) (fun k l => y k l / μ l) I = augmentedMinor z y I / ∏ t, μ (I t) := by
  have hM : (Matrix.of fun j i =>
      (Fin.cons (fun l => z l / μ l) (fun k l => y k l / μ l) : Fin (q + 1) → κ → K) j (I i)) =
      (Matrix.of fun j i => (Fin.cons z y : Fin (q + 1) → κ → K) j (I i)) *
        Matrix.diagonal fun i => (μ (I i))⁻¹ := by
    ext j i
    rw [Matrix.mul_diagonal]
    cases j using Fin.cases <;> simp [div_eq_mul_inv]
  rw [augmentedMinor, hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rfl

theorem exists_bounded_tangent_transform [Fintype κ] (v : AbsoluteValue K ℝ) (z : κ → K) (y : Fin q → κ → K) (b : κ)
    (hp : augmentedMinor z y ≠ 0) (hb : z b ≠ 0) :
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (augmentedMinor z y I) := by
  classical
  obtain ⟨I₁, hInitialValue, hI₁⟩ := exists_nonzero_minor_starting_at z y b hp hb
  have : Nonempty {J : Fin (q + 1) → κ // J 0 = b} := ⟨⟨I₁, hInitialValue⟩⟩
  obtain ⟨⟨I, hINeBot⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (q + 1) → κ // J 0 = b} => v (augmentedMinor z y J)
  have hpos : 0 < v (augmentedMinor z y I) := (v.pos hI₁).trans_le (hmax ⟨I₁, hInitialValue⟩)
  have hI : augmentedMinor z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (augmentedMatrix4 z y I)⁻¹ j.succ k.succ, fun j => (augmentedMatrix4 z y I)⁻¹ j.succ 0,
    fun j l => ?_, ?_⟩
  · have hAction4 : ∑ k, (Matrix.of fun j k : Fin q => (augmentedMatrix4 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (augmentedMatrix4 z y I)⁻¹ j.succ 0 * z l =
        ((augmentedMatrix4 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (q + 1) → κ → K) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [hAction4, inv_mulVec_eq_minor_ratio z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, hINeBot]⟩
  · have hDetAux4 := det_inv_tail_mul_det (augmentedMatrix4 z y I) (by rwa [det_augmentedMatrix])
    have hNonvanishing : augmentedMatrix4 z y I 0 0 = z b := by simp [augmentedMatrix4, hINeBot]
    rw [det_augmentedMatrix, hNonvanishing] at hDetAux4
    rw [← hDetAux4, map_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range fun J => v (augmentedMinor z y J)).bddAbove I) (v.nonneg _)

end ExistsRescaledBasisChange

open ExistsRescaledBasisChange

theorem weighted_tangent_normalization : ExistsRescaledBasisChange := by
  intro K _ v κ _ q z y μ b hli hμ hb
  have hp : augmentedMinor (fun l => z l / μ l) (fun k l => y k l / μ l) ≠ 0 := by
    obtain ⟨I, hI⟩ := exists_augmented_minor_ne_zero z y hli
    refine Function.ne_iff.mpr ⟨I, ?_⟩
    rw [Pi.zero_apply, augmented_minor_div_coords]
    exact div_ne_zero hI (Finset.prod_ne_zero_iff.mpr fun t _ => hμ (I t))
  have hzb : z b / μ b = 1 := by rw [← hb, div_self (hμ b)]
  obtain ⟨G, c, hle, hDetAux4⟩ := exists_bounded_tangent_transform v _ _ b hp (by rw [hzb]; exact one_ne_zero)
  refine ⟨G, c, fun j l => ?_, ?_⟩
  · have heq : ∑ k, G j k * y k l + c j * z l = μ l * (∑ k, G j k * (y k l / μ l) + c j * (z l / μ l)) := by
      rw [mul_add, Finset.mul_sum]
      field_simp [hμ l]
    rw [heq, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (hle j l)
  · rw [hzb, map_one] at hDetAux4
    simpa only [augmented_minor_div_coords, map_div₀, map_prod] using hDetAux4

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
